r"""How many values can satisfy some constraints?  Declarations of input sizes, and the bounds that follow from them.

    sizes: n, k, g.                    % the size parameters

    |k(X)| <= k.                       % at most k values of X
    |pos(I)| <= n + 1.
    |at(W, I, K)| <= n.
    |at(W, +I, K)| <= 1.               % for each I, at most one W and K
    |rewrite(+X, Y), k(Y)| <= g.       % constraints that hold together

See `docs/sizes.md`.  The notation is based on Vieira, Cotterell & Eisner, "Automating the Analysis of Parsing Algorithms
(and other Dynamic Programs)", section 5.2."""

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
from dyna.term import Subst, Term, fresh, is_var, term_vars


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

    def __init__(self, constraints, given, bound):
        self.constraints = tuple(constraints)
        self.given = frozenset(given)
        self.bound = bound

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
        return f'|{", ".join(pp(mark(c)) for c in self.constraints)}| <= {_SizePrinter().doprint(self.bound)}.'

    def steps(self, body):
        """Each way in which the constraints of this declaration are instances of constraints in `body`, as a pair:
        the variables that need a value, and those that have at most `bound` choices of values then.

        An instance, and not just something that unifies: a bound on `rewrite("ROOT",Y)` says nothing about `rewrite(X,Y)`."""
        *cs, given = fresh(Rule(Term('$decl', *self.constraints, Term('$given', *self.given)))).head.args
        def match(i, s, used):
            if i == len(cs):
                yield frozenset(term_vars(s(given))), frozenset(term_vars(used))
                return
            for b in body:
                s1 = Subst(s).cover(cs[i], b)
                if s1 is not Subst.FAIL: yield from match(i + 1, s1, (*used, b))
        return set(match(0, Subst(), ()))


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
        if self.implicit:
            # Enumerating `I < K` is too expensive, so builtins have no bound.
            return {(frozenset(), frozenset(term_vars(b)), Symbol(b.fn)) for b in body if not is_builtin(b)}
        return {(need, gives, d.bound) for d in self.decls for need, gives in d.steps(body)}

    def bound(self, head, body, V=()):
        """At most how many instances of `head` satisfy the constraints `body`, for each choice of values for `V`?

        Find the cheapest way to give all variables of the head a value.  Each step uses one declaration.  This covers
        all orders of the constraints.  Infinite if some variable cannot get a value."""
        goal = frozenset(term_vars(head))
        steps = self._steps(body)

        @lru_cache(None)
        def rest(V):
            if goal <= V: return sympy.Integer(1)
            options = [sympy.oo]
            for need, gives, cost in steps:
                if need <= V and not gives <= V:
                    options.append(cost and cost * rest(V | gives))     # zero, even if the rest is infinite
            return sympy.Min(*options)

        return rest(frozenset(V))

    def undeclared(self, body):
        "The constraints in `body` that no declaration mentions."
        if self.implicit: return set()
        body = [b for b in body if isinstance(b, Term) and b.fn != '$free' and not is_builtin(b) and term_vars(b)]
        return {b.signature for b in body
                if not any(Subst().cover(fresh(c), b) is not Subst.FAIL for d in self.decls for c in d.constraints)}
