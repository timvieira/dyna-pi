"""
Solve linearly recursive programs, i.e., systems of equations x = A x + b.
"""
from semirings.graph import WeightedGraph

from dyna import Program, TransformedProgram, Rule, SolverLimitation, canonicalize, fresh, unify


class LinearSolve(TransformedProgram):
    """
    The solution of a program with at most one subgoal per rule, not counting constants and built-ins.

    The unknowns are the items, i.e., the heads that the rules derive.  An item may have variables, and
    several items can match one subgoal: `f(3)` matches both `f(3)` and `f(X)`, and its value is the sum.
    So an equation has to name the items, and not the subgoal:

        goal += f(3).   f(3) += 5.   f(X) += 7.           goal = 1*f(3) + 1*f(X)
    """

    def __init__(self, p):
        self.A = WeightedGraph(p.Semiring)
        self.b = p.Semiring.chart()

        start = []; rules = []       # rules without a subgoal; the others, with their subgoal and the rest
        for r in p.fresh():
            subgoals = [x for x in r.body if not p.is_const(x) and not p.is_builtin(x)]
            if len(subgoals) > 1: raise SolverLimitation(f'not linear: {r}')
            if subgoals: rules.append((r, subgoals[0], [x for x in r.body if x is not subgoals[0]]))
            else:        start.append(r)

        # Find the items, and the equations on the way.
        agenda = []
        def found(x):
            if x not in self.A.N:
                self.A.N.add(x)
                agenda.append(x)
        for r in start:
            for x, c in self.coefficients(p, r):
                self.b[x] += c
                found(x)
        while agenda:
            y = agenda.pop()
            for r, subgoal, rest in rules:
                for _ in unify(subgoal, fresh(y)):
                    for x, c in self.coefficients(p, r.derive(r.head, *rest)):
                        found(x)
                        self.A.edge(x, y, c)

        sol = self.A.solve_right(self.b)
        super().__init__('linear-solve', p, [Rule(x, v) for x, v in sol.items()])

    def coefficients(self, p, r):
        "The items that `r` derives, with their coefficients.  It has only constants and built-ins left."
        for q in Program([r], inputs='', outputs='', semiring=p.semiring).run_builtins():
            if not q.is_const(): raise SolverLimitation(f'cannot evaluate the built-ins in {r}')
            [c] = q.body
            yield canonicalize(q.head), c
