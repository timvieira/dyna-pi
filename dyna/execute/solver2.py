"""
Forward chaining with an agenda.  Items may have variables, but there are no other delayed constraints.
"""


from arsenal.datastructures.heap import LocatorMaxHeap
from arsenal import colors, Integerizer

from dyna import (
    unify, fresh, Term, canonicalize, snap, is_ground, InstFault
)

from dyna.builtin import BuiltinConstraint, NotMatchesConstraint, cmps, is_builtin
from dyna.dom import is_dom
from dyna.execute.base import BaseSolver
from dyna.execute.chart import Chart, relation
from dyna.term import bind, match_ground, undo


class Solver(BaseSolver):
    """
    Dyna inference which supports nonground updates.
    """

    def __init__(self, program, debug=False, priority=None, AgendaType=LocatorMaxHeap):
        self.chart = Chart()
        self.change = {}
        self.agenda = AgendaType()
        self.debug = debug
        self.priority = priority

        self.intern = Integerizer()

        self.pops = 0
        self.pops1 = 0
        self.pushes = 0

        super().__init__(program)

        # The subgoals that an item can match, by relation.  We bind the variables of the rules, so we use our own copy.
        self.drivers = {}
        for r in map(fresh, self.program):
            subgoals = [i for i, b in enumerate(r.body) if not self.program.is_const(b)]
            has_builtins = any(is_builtin(r.body[i]) for i in subgoals)
            for i in subgoals:
                self.drivers.setdefault(relation(r.body[i]), []).append((r, i, has_builtins))

    def __repr__(self):
        return f'Solver{"*" if self.agenda else ""} {self.sol()}'

    def update(self, item, Δ):

        # Canonical items are equal if they only differ in the names of their variables.  Nobody may
        # bind these variables.
        item = canonicalize(item)

        self.pushes += 1

        # Consult `priority` on the item TERM, *before* interning or
        # recording it. A pruned update (priority -> None) must leave
        # no trace: otherwise a rule that grounds out unboundedly many
        # distinct pruned items still blows up `self.intern` /
        # `self.change` even though nothing reaches the agenda/chart.
        # (Previously `priority` received the interned *int*, and the
        # prune happened only after intern + change-buffer insertion.)
        if self.priority is None:
            p = -self.pushes
        else:
            p = self.priority(item)
            if p is None:                # prune: discard entirely
                return

        if self.debug: print(f'    {colors.yellow % "push"}: {item} += {Δ}')

        item = self.intern(item)
        if item not in self.change:
            self.change[item] = Δ
            self.agenda[item] = p
        else:
            self.change[item] += Δ
            # First in, first out: an item that is waiting keeps its place.  Otherwise, an item that gets many updates
            # waits for a long time, while we propagate values that do not have its contribution yet.
            if self.priority is not None: self.agenda[item] = p

    def __setitem__(self, item, v):
        self.chart[canonicalize(item)] = v

    def _forward_chaining(self):
        for r in self.program: self.init_rule(r)
        while self.agenda:
            [a, _] = self.agenda.popitem()
            Δ = self.change.pop(a)
            a = self.intern[a]
            self.pops += 1
            # don't propagate if unchanged
            old = self.chart.get(a)          # None if it is new
            new = Δ if old is None else old + Δ
            if self.approx_equal(new, self.zero if old is None else old):
                if self.debug: print(f'{colors.light.yellow % "pop"}: {a} ... no change')
                continue
            # update the chart with the Δ update
            self.chart[a] = new
            self.pops1 += 1   # pop actually result in propagation
            if self.debug: print(f'{colors.light.yellow % "pop"}: {a} += {Δ}', colors.magenta % f'(old: {old}, new: {new})')
            # ground out rules against the current chart
            for r, v in self.drive_rules(a, old, Δ):
                self.update(r.head, v)
        return self

    def drive_rules(self, a, old, Δ):
        "Drive rules affected by the item `a`, whose value was `old` and changed by `Δ`."
        k = relation(a)
        if k is None:
            drivers = [d for ds in self.drivers.values() for d in ds]
        else:
            drivers = [*self.drivers.get(k, ()), *self.drivers.get(None, ())]

        if is_ground(a):
            match, item = match_ground, a
        else:
            match, item = bind, fresh(a)

        trail = []
        for r, i, has_builtins in drivers:
            try:
                if match(r.body[i], item, trail):
                    for v in self.join_change(r.body, 0, self.one, i, a, old, Δ):
                        # Only the builtins and the items with variables can leave a variable without a value.
                        if has_builtins or self.chart.open: v = v * self.program.multiple(r)
                        yield r, v
            finally:
                undo(trail)

    def join_change(self, xs, j, value, i, a, old, Δ):
        # The semi-naive update.  Subgoal i gets Δ, those before it see `a` with its old value,
        # and those after it see the new one.  A nonground `a` can match several subgoals that do
        # not unify with each other, so the test is on the chart item and not on the subgoals.
        self.prefix_firings += 1
        if j == len(xs):
            yield value
        elif j == i:
            yield from self.join_change(xs, j+1, value * Δ, i, a, old, Δ)
        else:
            for v in self.lookup_vals(xs[j], (a, old) if j < i else None):
                yield from self.join_change(xs, j+1, value * v, i, a, old, Δ)

    def lookup_vals(self, q, was=None):
        """
        Answer query `q` by matching it against the chart,
        returns a stream of bindings to `q` and emits contribs.
        With `was = (item, value)`, that item is read with that value.
        """
        q = snap(q)

        # special handling for constants.
        if self.program.is_const(q):
            yield q

        elif not isinstance(q, Term):
            raise InstFault(f'query mode not supported: {q}')

        elif not is_builtin(q):
            yield from self.chart.lookup(q, was)

        elif isinstance(q, BuiltinConstraint):
            for r in q.run(self.program):
                if r.is_const():
                    yield self.one
                else:
                    raise InstFault()

        elif q.fn == '$not_matches':
            for r in NotMatchesConstraint(*q.fargs).run(self.program):
                if r.is_const():
                    yield self.one
                else:
                    raise InstFault()

        elif is_dom(q):
            yield self.one           # `multiple` counts the variables that are left at the end

        elif q.fn == '=':
            x,y = q.args
            for _ in unify(x,y):
                yield self.one

        elif q.fn in cmps and q.arity == 2:
            x,y = q.args
            x = snap(x)
            y = snap(y)
            if is_ground(x) and is_ground(y):
                if cmps[q.fn](x, y): yield self.one
            else:
                raise InstFault(f'query mode not supported: {q}')

        elif q.fn == 'is':
            for _ in self.builtins(q):
                yield self.one

        else:
            yield from self.chart.lookup(q, was)
