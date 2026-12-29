"""The solution of a program without a semiring: a formal power series for each item.

A series gives a count to each product of the program's symbols.  Recursive programs have infinite ones, so a series
is kept as the program and an item, and everything is computed on demand:

    x = Program('x += 0.3.  x += 0.5*x*x.').series('x')
    x                            0.3 + 0.3*0.3*0.5 + 2#0.3*0.3*0.3*0.5*0.5 + ...
    x.lift_semiring(NonNeg)      0.36754...

These series are the free ω-continuous semiring.  So it makes no difference whether we choose the semiring before or after
solving, if it is ω-continuous.  They are compared up to the order of the factors."""
import math
from collections import defaultdict

from semirings import Free, truncated
from semirings.series import distance

from dyna import Program, Rule, SolverLimitation, Term, snap, syntax
from dyna.dom import is_dom
from dyna.term import Constant, gen_functor
from dyna.util.graphs import tarjan


class Series:
    "The value of the item `item` in the program `p`, summed over the variables of the item."

    def __init__(self, p, item):
        assert p.semiring is Free, 'only a program without a semiring has a series'
        self.program = p
        self.item = syntax.term(item) if isinstance(item, str) else item
        self._exact = None

    def lift_semiring(self, S):
        "The value in the semiring `S`.  It is the sum over all derivations if `S` is ω-continuous."
        p, goal = self._with_goal()
        return _value(p.lift_semiring(S).newton(), goal)

    def _with_goal(self):
        goal = Term(gen_functor('$value'))
        return Program([*self.program, Rule(goal, self.item)]), goal

    def truncate(self, degree):
        "The products with at most `degree` factors, with their exact counts."
        return self.lift_semiring(truncated(degree))

    def exact(self):
        "The series as a constant with sums, products and stars.  None if the solver finds none, as for most nonlinear recursion."
        if self._exact is None:
            try: self._exact = [_value(*_solve_by_groups(*self._with_goal()))]
            except SolverLimitation: self._exact = [None]
        return self._exact[0]

    def metric(self, other, tol=2**-10):
        """An upper bound on the distance, which is off by less than `tol`.  See `semirings.series.distance`.

        It is 0 only if the series are known to be equal.  This looks at products with up to log2(1/tol) factors."""
        if self is other: return 0
        x, y = self.exact(), other.exact()
        if x is not None and y is not None and x.metric(y) == 0: return 0
        last = max(0, math.ceil(math.log2(1 / tol)))
        degree = 0
        while True:
            d = distance(self.truncate(degree).terms, other.truncate(degree).terms)
            rest = 2.0 ** -(degree + 1)             # at most, for longer products
            if d >= rest: return d
            if degree == last: return rest
            degree = min(last, 2 * degree + 1)

    def __add__(self, other): return self._combine(other, lambda s, x, y: [Rule(s, x), Rule(s, y)])
    def __mul__(self, other): return self._combine(other, lambda s, x, y: [Rule(s, x, y)])

    def star(self):
        # Define s = 1 + x s.
        s = Term(gen_functor('$series'))
        rules, x = self._as_definition()
        return Series(Program([*rules, Rule(s), Rule(s, x, s)]), s)

    def _combine(self, other, define):
        s = Term(gen_functor('$series'))
        (rules, x), (more, y) = self._as_definition(), other._as_definition()
        return Series(Program([*rules, *more, *define(s, x, y)]), s)

    def _as_definition(self):
        "The rules for a new item without variables that has this value.  They share no relation with another program."
        p, goal = self._with_goal()
        new = {}
        def rename(b):
            b = snap(b)
            if not isinstance(b, Term) or p.is_builtin(b) or is_dom(b): return b
            if b.signature not in new: new[b.signature] = gen_functor('$')
            return Term(new[b.signature], *b.args)
        return [Rule(rename(r.head), *map(rename, r.body)) for r in p], rename(goal)

    def __repr__(self):
        x = self.exact()
        if x is not None and len(repr(x)) <= 200: return repr(x)
        degree = 1
        while True:
            t = self.truncate(degree)
            if len(t.terms) >= 4 or degree >= 9: return f'{t} + ...' if t.terms else '...'
            degree += 2


def _value(chart, goal):
    S = chart.semiring
    return S.sum(S.product(r.body) for r in chart if r.head == goal)


def _solve_by_groups(p, goal):
    """Solve one group of mutually recursive relations after the other, starting with what the others need.

    Each group has to be linear in itself.  Then the solution is exact, and has a star for each cycle."""
    def subgoals(r): return [b for b in map(snap, r.body) if not p.is_const(b) and not p.is_builtin(b) and not is_dom(b)]
    if not all(isinstance(x, Term) for r in p for x in [snap(r.head), *subgoals(r)]):
        raise SolverLimitation('a head or a subgoal is a variable')
    rules = defaultdict(list)
    for r in p: rules[snap(r.head).signature].append(r)

    chart = Program(semiring=Free)
    for group in tarjan(lambda f: [b.signature for r in rules[f] for b in subgoals(r)], [goal.signature]):
        group = set(group)
        q = Program(semiring=Free)
        for f in group:
            for r in rules[f]:
                own = [k for k, b in enumerate(map(snap, r.body)) if isinstance(b, Term) and b.signature in group]
                if len(own) > 1: raise SolverLimitation(f'not linear: {r}')
                ys = r.body
                if own:
                    [k] = own
                    q[r.head] = chart[ys[:k]] * Constant(ys[k], ys[k]) * chart[ys[k+1:]]
                else:
                    q[r.head] = chart[ys]
        for r in q.solve_linear(): chart.append(r)
    return chart, goal
