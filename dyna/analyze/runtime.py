import warnings

from arsenal import colors

from dyna import Program, Rule, fresh, term_vars, unify, Subst
from dyna.analyze import TypeAnalyzer

from functools import lru_cache
cache = lru_cache(maxsize=None)   # for python 3.8, otherwise use functools.cache


DEBUG = 0

import sympy
#sympy.init_printing(use_unicode=True)

_syms = {}
def Symbol(x):
    if x not in _syms:
        assert isinstance(x, str), x
        _syms[x] = sympy.Symbol(x, positive=True, integer=True)
    return _syms[x]
def Simplify(x):
    if isinstance(x, Param): x = x.x
    return sympy.factor(sympy.expand(x))
#def Pretty(x):
#    #return sympy.pretty(x)
#    return x


class Param:
    "Wrapper to facilitate operator overloading"
    def __init__(self, x):
        assert not isinstance(x, Param), type(x)
        self.x = x
    def __add__(self, y):
        return Param(self.x + y.x)
    def __radd__(self, y):
        return self + Param(y)
    def __mul__(self, y):
        if self.x == 0 or y.x == 0: return Param(sympy.Integer(0))    # even if the other is infinite
        return Param(self.x * y.x)
    def min(self, y):
        return Param(sympy.Min(self.x, y.x))
    def __xor__(self, y):
        return self.min(y)
    def __repr__(self):
        return f'{self.x}'


def type_bound(S, stype, V):
    assert isinstance(S, TypeAnalyzer) and isinstance(stype, Rule)
    assert set(V) <= term_vars(stype)
    q = Program([fresh(stype)])
    ts = []
    T = S.intersect(q)
    for t in T:
        for _ in unify(t.head, stype.head):
            ts.append(warn_undeclared(S, stype_bound(S, t, V), t.body))
    return sum(ts)


# Every simple type has an item as its head and constraints as its body
def stype_bound(S, s, V, context=()):
    "At most how many items have the simple type `s`, if the variables `V` have values and the constraints `context` hold?"
    bound = S.sizes.bound(s.head, [*s.body, *context], V)
    if bound == sympy.oo: bound = S.count_items(s.head, V)
    return Param(bound)


def warn_undeclared(S, bound, constraints):
    "Say which declarations may be missing if `bound` is infinite."
    if bound.x == sympy.oo:
        missing = S.sizes.undeclared(constraints)
        if missing:
            names = ', '.join(f'{fn}/{arity}' for fn, arity in sorted(missing))
            warnings.warn(f'infinite bound; no size is declared for {names}', stacklevel=3)
    return bound


class Runtime:

    def __init__(self, S, fast_mode=False):
        self.S = S
        self.fast_mode = fast_mode

    def __call__(self, r):
        if isinstance(r, (list, Program)):
            return sum([self(s) for s in r])
        else:
            assert isinstance(r, Rule), r
            bound = self._suffixtime(frozenset(r.body), frozenset([]), frozenset())
            return warn_undeclared(self.S, bound, {c for b in r.body for _, t in self.lookup(b, Subst()) for c in t.body})

    @cache
    def _suffixtime(self, suffix, C, V):
        r"""
        Recursive function tells us the optimal "suffix runtime" for a rule when
        given an unordered set of subgoals have already been grounded \prefixset.
        Let $\mathcal{C}$ be the union of the constraints for subgoals in prefix.}
        """

        best = Param(sympy.oo)
        S = self.S

        if DEBUG:
            indent = '    '*len(suffix)
            m = lambda x: colors.render(colors.magenta % x)

        # Optimize over the choice of next subgoal from the set of remaining subgoals

        if DEBUG:
            print(indent, m('suffix:'), suffix or {},
                  m('bound vars:'), set(V) or {},
                  m('context:'), C or {})

        if len(suffix) == 0:
            if DEBUG: print(indent, colors.yellow % 'cost:', 1)
            return Param(1)

        for passenger in (
                # XXX: hack to make things run fast; avoid exponential-time search over subsets
                list(suffix)[:1] if self.fast_mode else suffix
        ):
            # sum over simple types for the chosen subgoal $\est{b}

            t = Param(0)

            if DEBUG: print(indent, colors.yellow % 'pick subgoal:', passenger)

            for (subst1, passenger_stype) in self.lookup(passenger, Subst()):

                s1 = S.rewrites(subst1(Rule(passenger, *passenger_stype.body, *C)))

                if DEBUG:
                    print(indent+'  ', m('simple type:'), passenger_stype)
                    print(indent+'  ', m('simplified:'), s1)

                if s1 is None: continue

                C2 = frozenset(s1.body)   # latest constraint closure
                V1 = frozenset(term_vars(subst1(tuple(V))))      # n.b., substitutions ignore sets

                # upper bound on cardinality of moded query of the current simple type
                # The upper bound $\Sp$ is itself a min as we have seen before.

                q = stype_bound(S, passenger_stype, V1, context = [*subst1(tuple(C)), *C2])

#                ppp = PrettyPrinter(color=False).print
#                ppp('run subgoal', passenger, '::', passenger_stype)
#                ppp('  in mode:', set(V), '==> +', set(term_vars(passenger) - set(V)))
#                ppp('  guarantees:', set(C), '==>', '+', set(C2 - C))
#                assert C <= C2

                if DEBUG:
                    print(indent+'  ',
                          m('max passengers'), q,
                          m('for'), passenger_stype,
                          m('given'), set(term_vars(passenger_stype) & V) or {})

                t += q * self._suffixtime(
                    frozenset(subst1(tuple(suffix - {passenger}))),
                    C2,
                    V1 | frozenset(term_vars(subst1(passenger))),   # [2022-01-17 Mon] assumes fully bound return, can generalize to other modes later.
                )

            best ^= t

            if DEBUG: print(indent, colors.yellow % 'cost:', t)

        return Param(1) + best

    def lookup(self, b, subst):

        if self.S.chart.is_builtin(b):
            # XXX: we (naively) assume that only fully bound builtins will run.
            #if term_vars(b) <= subst:
            #warnings.warn('naughty builtin assumption')
            yield (subst, Rule(b, b))

        for s in self.S.chart:
            subst1 = subst.copy().mgu(s.head, b)
            if subst1 is None: continue
            yield (subst1, subst1(Rule(b, *s.body)))
