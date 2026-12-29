r"""How many values can satisfy some constraints?  Declarations of input sizes, and the bounds that follow from them.

    sizes: n, k, g.                    % the size parameters

    |k(X)| <= k.                       % at most k values of X
    |pos(I)| <= n + 1.
    |at(W, I, K)| <= n.
    |at(W, +I, K)| <= 1.               % for each I, at most one W and K
    |rewrite(+X, Y), k(Y)| <= g.       % constraints that hold together

See `docs/sizes.md`.  The notation is based on Vieira, Cotterell & Eisner, "Automating the Analysis of Parsing Algorithms
(and other Dynamic Programs)", section 5.2."""

import math
from collections import defaultdict
from functools import lru_cache

import sympy
from sympy.printing.precedence import PRECEDENCE
from sympy.printing.str import StrPrinter

from dyna.analyze.runtime import Symbol
from dyna.builtin import is_builtin
from dyna.exceptions import DynaParserException
from dyna.pretty import PrettyPrinter
from dyna.rule import Rule
from dyna.syntax import DynaTransformer, Parser, grammar, add_ops, ops
from dyna.term import Subst, Term, Var, canonicalize, fresh, is_var, term_vars, unify
from dyna.util import tarjan


class SizeError(DynaParserException):
    "A size declaration that makes no sense."


#_______________________________________________________________________________
# Syntax

class SizeTransformer(DynaTransformer):

    def sizes(self, x):
        return x

    def size_params(self, x):
        _, *names, _ = x
        return ('params', names)

    def size_bound(self, x):
        *constraints, _, bound, _ = x
        return ('bound', constraints, bound)


# Terms are the same as in the main language, but the statements are different.  Inside of |...|, the operator `|` needs
# parentheses, as in a list (`expr3`).
parser = Parser(grammar + add_ops(ops) + r"""
sizes: (size_params | size_bound)*

SIZES.10000001: /sizes?:\s+/
size_params: SIZES functor ("," functor)* EOR
size_bound: "|" expr3 ("," expr3)* "|" LTE expr3 EOR
""", start='sizes', transformer=SizeTransformer())


class SizeDecl:
    """For each choice of values for the variables `given`, at most `bound` choices of the others satisfy all `constraints`."""

    def __init__(self, constraints, given, bound, constant=None):
        self.constraints = tuple(constraints)
        self.given = frozenset(given)
        self.bound = bound
        self.constant = constant       # only for the builtins: a pair (test, X), where X has to match a constant that passes

    @classmethod
    def from_terms(cls, constraints, bound, params):
        given = set()
        constraints = [_unmark(c, given) for c in constraints]
        for c in constraints:
            if not isinstance(c, Term): raise SizeError(f'not a constraint: {_pp(c)}')
        return cls(constraints, given, _polynomial(bound, params))

    def __repr__(self):
        def mark(t):
            if is_var(t): return Term('+', t) if t in self.given else t
            return Term(t.fn, *map(mark, t.args)) if isinstance(t, Term) else t
        pp = PrettyPrinter(color=False)
        cs = [f'({pp(mark(c))})' if c.fn == '=' else pp(mark(c)) for c in self.constraints]
        return f'|{", ".join(cs)}| <= {_SizePrinter().doprint(self.bound)}.'

    def steps(self, body):
        """Each way in which the constraints of this declaration are instances of constraints in `body`, as a pair:
        the variables that need a value, and those that have at most `bound` choices of values then.

        An instance, and not just something that unifies: a bound on `rewrite("ROOT",Y)` says nothing about `rewrite(X,Y)`."""
        test, constant = self.constant or (None, None)
        *cs, given, constant = fresh(Rule(Term('$decl', *self.constraints, Term('$given', *self.given), constant))).head.args
        def match(i, s, used):
            if i == len(cs):
                if test and not test(s(constant)): return
                yield frozenset(term_vars(s(given))), frozenset(term_vars(used))
                return
            for b in body:
                s1 = Subst(s).cover(cs[i], b)
                if s1 is not Subst.FAIL: yield from match(i + 1, s1, (*used, b))
        return set(match(0, Subst(), ()))


def _nonzero(x):
    return isinstance(x, (int, float)) and x != 0 and math.isfinite(x)


def _positive(x):
    return _nonzero(x) and x > 0


class _SizePrinter(StrPrinter):
    "Print a size in the notation of the declarations."
    def _print_Pow(self, e, rational=False):
        return f'{self.parenthesize(e.base, PRECEDENCE["Pow"])}^{e.exp}'
    def _print_Min(self, e):
        return f'min({self.stringify(e.args, ", ")})'


def _pp(x):
    return PrettyPrinter(color=False)(x)


def _unmark(t, given):
    "Remove the marks from `t`, as in `+X`, and add the variables that had one to `given`."
    if not isinstance(t, Term): return t
    if t.fn == '+' and t.arity == 1:
        [x] = t.args
        if not is_var(x): raise SizeError(f'`+` can only mark a variable: {_pp(t)}')
        given.add(x)
        return x
    return Term(t.fn, *(_unmark(x, given) for x in t.args))


def _polynomial(t, params):
    "Sizes may only use operations that never decrease when a parameter grows."
    if is_var(t):
        raise SizeError(f'{_pp(t)} is a variable, but size parameters are lower case')
    if not isinstance(t, Term):
        if isinstance(t, bool) or t != int(t) or t < 0: raise SizeError(f'not a size: {t}')
        return sympy.Integer(int(t))
    if t.arity == 0:
        if t.fn not in params: raise SizeError(f'unknown size parameter `{t.fn}`; declare it with `sizes: {t.fn}.`')
        return Symbol(t.fn)
    if t.signature == ('^', 2) and type(t.args[1]) is int and t.args[1] >= 0:
        return _polynomial(t.args[0], params) ** t.args[1]
    if t.signature in {('+', 2), ('*', 2)} or t.fn == 'min':
        f = {'+': sympy.Add, '*': sympy.Mul, 'min': sympy.Min}[t.fn]
        return f(*(_polynomial(x, params) for x in t.args))
    raise SizeError(f'not a size: {_pp(t)}')


#_______________________________________________________________________________
# Builtins

# How many solutions a builtin has.  Comparisons such as `X < Y` have no entry, as they only filter, and neither do
# `Z is X + Y` with only `Z` (a string can be split in many places) and `range`.  This assumes exact arithmetic on
# finite numbers:  `inf is inf + Y` holds for every number Y, and so does `1e20 is 1e20 + Y` for small Y, by rounding.
BUILTIN_SIZES = """
|(+X = Y)| <= 1.             |(X = +Y)| <= 1.

|Z is +X + +Y| <= 1.         |+Z is +X + Y| <= 1.        |+Z is X + +Y| <= 1.
|Z is +X - +Y| <= 1.         |+Z is +X - Y| <= 1.        |+Z is X - +Y| <= 1.
|Z is +X * +Y| <= 1.
|+Z is X / +Y| <= 1.

|Z is -(+X)| <= 1.           |+Z is -X| <= 1.
|Z is abs(+X)| <= 1.         |+Z is abs(X)| <= 2.
|Z is !(+X)| <= 1.           |+Z is !X| <= 1.
|Z is int(+X)| <= 1.         |Z is str(+X)| <= 1.

|Z is min(+X, +Y)| <= 1.     |Z is max(+X, +Y)| <= 1.
|Z is (+X < +Y)| <= 1.       |Z is (+X <= +Y)| <= 1.
|Z is (+X > +Y)| <= 1.       |Z is (+X >= +Y)| <= 1.
|Z is (+X == +Y)| <= 1.      |Z is (+X != +Y)| <= 1.
"""

# These need a constant C, because of zero:  every number Y solves `0 is 0 * Y`, and every Z solves `Z is 0 / 0`.
NONZERO_SIZES = """
|+Z is +C * Y| <= 1.         |+C is +X / Y| <= 1.
"""

# Here X can be a string, and then a negative number is like zero:  every string X solves `"" is X * -1`.
POSITIVE_SIZES = """
|+Z is X * +C| <= 1.         |Z is +X / +C| <= 1.
"""


def _builtin_key(c):
    [_, y] = c.args
    return (c.fn, y.signature) if c.fn == 'is' and isinstance(y, Term) else c.fn


@lru_cache(None)
def builtin_decls():
    "The declarations for each builtin."
    decls = list(Sizes(BUILTIN_SIZES).decls)
    for test, src in [(_nonzero, NONZERO_SIZES), (_positive, POSITIVE_SIZES)]:
        for d in Sizes(src).decls:
            [C] = [v for v in d.given if v.name == 'C']
            decls.append(SizeDecl(d.constraints, d.given, d.bound, constant=(test, C)))
    # `Z is +X`, where the operator looks like a mark
    X, Z = Var('X'), Var('Z')
    for v in (X, Z):
        decls.append(SizeDecl([Term('is', Z, Term('+', X))], [v], sympy.Integer(1)))
    table = defaultdict(list)
    for d in decls:
        table[_builtin_key(d.constraints[0])].append(d)
    return table


#_______________________________________________________________________________
# Bounds

class Sizes:
    """Size declarations.  Without a source, each constraint `c(...)` has its own implicit parameter: |c(...)| <= c."""

    def __init__(self, src=None):
        self.implicit = src is None
        self.params = []
        self.decls = []
        if src is None: return
        statements = parser(src)
        for kind, *x in statements:
            if kind == 'params': self.params.extend(x[0])
        for kind, *x in statements:
            if kind == 'bound': self.decls.append(SizeDecl.from_terms(*x, self.params))

    def __repr__(self):
        if self.implicit: return 'Sizes(implicit)'
        return '\n'.join([f'sizes: {", ".join(self.params)}.'] * bool(self.params) + [str(d) for d in self.decls])

    def check(self, known):
        "Raise an error if a declaration is about a constraint that is not builtin and does not have a signature in `known`."
        for d in self.decls:
            for c in d.constraints:
                if not is_builtin(c) and c.signature not in known:
                    raise SizeError(f'{d}  There is no constraint {c.fn}/{c.arity}.  Sizes are about the constraints in '
                                    'the bodies of the input types, not about items.')

    def _steps(self, body):
        body = {b for b in body if isinstance(b, Term)}
        steps = {(need, gives, d.bound) for b in body if b.signature in {('=', 2), ('is', 2)}
                 for d in builtin_decls().get(_builtin_key(b), ()) for need, gives in d.steps([b])}
        if self.implicit:
            return steps | {(frozenset(), frozenset(term_vars(b)), Symbol(b.fn)) for b in body if not is_builtin(b)}
        return steps | {(need, gives, d.bound) for d in self.decls for need, gives in d.steps(body)}

    def bound(self, head, body, V=(), items=(), count=None):
        """At most how many instances of `head` satisfy the constraints `body`, for each choice of values for `V`?

        Find the cheapest way to give all variables of the head a value.  Each step uses one declaration.  This covers
        all orders of the constraints.  Infinite if some variable cannot get a value.

        The body can also have `items`.  At most `count(x, V)` instances of the item `x` exist for given values of `V`."""
        goal = frozenset(term_vars(head))
        steps = self._steps(body)

        @lru_cache(None)
        def rest(V):
            if goal <= V: return sympy.Integer(1)
            options = [sympy.oo]
            for need, gives, cost in steps:
                if need <= V and not gives <= V:
                    options.append(cost and cost * rest(V | gives))     # zero, even if the rest is infinite
            for x in items:
                xs = frozenset(term_vars(x))
                if not xs <= V:
                    cost = count(x, xs & V)
                    options.append(cost and cost * rest(V | xs))
            return sympy.Min(*options)

        return rest(frozenset(V))

    def undeclared(self, body):
        "The constraints in `body` that no declaration mentions."
        if self.implicit: return set()
        body = [b for b in body if isinstance(b, Term) and b.fn != '$free' and not is_builtin(b) and term_vars(b)]
        return {b.signature for b in body
                if not any(Subst().cover(fresh(c), b) is not Subst.FAIL for d in self.decls for c in d.constraints)}


class ItemCounts:
    """At most how many items can the rules of a program derive?

    The simple types of the items cannot mention the local variables of a rule.  For `b(Z) += a(X) * (Z is X + 1)` they
    say nothing about Z, although there is only one Z for each X.  So here we look at the whole bodies.

    Each item is the head of some instance of a rule, whose subgoals are items as well.  So they have simple types, and the
    constraints of these hold.  Besides, there are only so many items to choose from for each subgoal.  We count those
    first, so the subgoals may not depend on the head.  The types of the others can be used all the same."""

    def __init__(self, S):
        self.S = S
        self._memo = {}
        # relation -> number of its strongly connected component
        deps = defaultdict(list)
        for r in S.program:
            deps[r.head.signature] += [b.signature for b in r.body if isinstance(b, Term)]
        self._component = {x: i for i, xs in enumerate(tarjan(lambda x: deps.get(x, ()), list(deps))) for x in xs}
        self._relations = frozenset(deps)

    def __call__(self, x, V):
        "For given values of the variables `V`, at most how many instances of `x` are there?"
        if x.signature not in self._relations: return sympy.oo      # not an item, or an input without a type
        marks = Term('$given', *(v for v in term_vars(x) if v in V))
        key = canonicalize(Term('$count', x, marks))
        if key not in self._memo:
            self._memo[key] = sympy.Add(*self._from_rules(x, marks))
        return self._memo[key]

    def _from_rules(self, x, marks):
        S = self.S
        x, marks = fresh(Term('$count', x, marks)).args
        for r in S.program:
            r = fresh(r)
            for _ in unify(r.head, x):
                subgoals = [b for b in r.body if isinstance(b, Term) and b.signature in self._relations
                            and self._component[b.signature] != self._component[r.head.signature]]
                for constraints in S.chart.join(*r.body):
                    t = S.rewrites(Rule(Term('$count', x, marks, *subgoals), *constraints), drop_built=False)
                    if t is None: continue
                    head, given, *items = t.head.args
                    yield S.sizes.bound(head, t.body, term_vars(given), items, self)
