"""
Dyna inference which supports nonground updates, but no other delayed constraints.
"""


from arsenal.datastructures.heap import LocatorMaxHeap
from arsenal import colors, Integerizer

from dyna.rule import to_value
from dyna import (
    unify, fresh, Term, canonicalize, snap, is_ground, is_var,
    InstFault
)

from dyna.builtin import BuiltinConstraint, NotMatchesConstraint, cmps
from dyna.dom import is_dom
from dyna.execute.base import BaseSolver


class Solver(BaseSolver):
    """
    Dyna inference which supports nonground updates.
    """

    def __init__(self, program, debug=False, priority=None, AgendaType=LocatorMaxHeap):
        self.program = program

        self.chart = {}
        self.relations = {}          # the chart by relation: {relation: {item: is it ground?}}
        self.change = {}
        self.agenda = AgendaType()
        self.debug = debug
        self.priority = priority

        self.intern = Integerizer()

        self.pops = 0
        self.pops1 = 0
        self.pushes = 0

        super().__init__(program)

    def __repr__(self):
        return f'Solver{"*" if self.agenda else ""} {self.sol()}'

    def user_query(self, q, **kwargs):
        """
        Answer user query `q`, returns a (mostly consolidated)
        program with += aggregators.
        """
        return super().user_query(q, **kwargs).constant_folding().sort()

    def update(self, item, Δ):

        # I think canonicalize is enough - no need to call fresh;
        # canonicalize will also (conveniently) intern all items (both ground and nonground).
        # I guess that's not useful to this implementation because we mutate the item and,
        # therefore, have to freshen it when we grab it from the chart :-/

        if self.debug: print(f'    push: {item} += {Δ}')

        item = fresh(item)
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

        item = self.intern(item)
        if item not in self.change:
            self.change[item] = Δ
        else:
            self.change[item] += Δ
        self.agenda[item] = p

    def __setitem__(self, item, v):
        # TODO: update indexes

        item = canonicalize(item)

#        i = self.ix.get(item)
#        if i is None:
#            self.ix[item] = len(self.ix)
#            self.chart_p.append(Rule(item, v))
#        else:
#            r = self.chart_p[i]
#            [V] = r.body
#            self.chart_p[i] = Rule(r.head, V + v)

        self.chart[item] = v
        self.relations.setdefault(self._relation(item), {}).setdefault(item, is_ground(item))

    @staticmethod
    def _relation(x):
        "The signature of `x`, or None if `x` can match terms of any relation, as `X` and `F(1)` do."
        return x.signature if isinstance(x, Term) and not is_var(x.fn) else None

    def _candidates(self, q):
        "The chart items that may unify with `q`, and whether they are ground."
        relation = self._relation(q)
        for k in list(self.relations) if relation is None else (relation, None):
            yield from self.relations.get(k, {}).items()

    def _forward_chaining(self):
        for r in self.program: self.init_rule(r)
        while self.agenda:
            [a, _] = self.agenda.popitem()
            Δ = self.change.pop(a)
            a = self.intern[a]   # note: fresh happens later when we drive
            self.pops += 1
            # don't propagate if unchanged
            old = self.chart.get(a, self.zero)
            new = old + Δ
            if self.approx_equal(new, old):
                if self.debug: print(f'pop: {fresh(a)} ... no change')
                continue
            # update the chart with the Δ update
            self[a] = new
            self.pops1 += 1   # pop actually result in propagation
            if self.debug: print(f'pop: {a} += {Δ}', colors.magenta % f'(old: {old}, new: {new})')
            # ground out rules against the current chart
            for s, v in self.drive_rules(fresh(a), old, Δ):
                self.update(s.head, v)
        return self

    def drive_rules(self, a, old, Δ):
        "Drive rules affected by item `a`."
        for r in self.program:
            for v in self.drive_rule(r, a, old, Δ):
                yield (r, v)

    def drive_rule(self, r, a, old, Δ):
        # The semi-naive update.  Subgoal i gets Δ, those before it see `a` with its old value,
        # and those after it see the new one.  A nonground `a` can match several subgoals that do
        # not unify with each other, so the test is on the chart item and not on the subgoals.
        key = canonicalize(a)
        for i, b in enumerate(r.body):    # TODO: use subgoal rule index
            for _ in unify(a, b):
                for u in self.join(r.body[:i], self.one, was=(key, old)):
                    for v in self.join(r.body[i+1:], u * Δ):
                        yield v * self.program.multiple(r)

    def join(self, xs, value, was=None):
        self.prefix_firings += 1
        if len(xs) == 0:
            yield value
        else:
            for v in self.lookup_vals(xs[0], was):
                yield from self.join(xs[1:], value * v, was)

    def lookup_vals(self, q, was=None):
        """
        Answer query `q` by matching it against the chart,
        returns a stream of bindings to `q` and emits contribs.
        With `was = (item, value)`, that item is read with that value.
        """
        q = snap(q)

        # special handling for constants.
        if self.program.is_const(q):
            yield to_value(q, self.Weight)
            return

        elif not isinstance(q, Term):
            raise InstFault(f'query mode not supported: {q}')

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
            return

        elif q.fn in cmps and q.arity == 2:
            x,y = q.args
            x = snap(x)
            y = snap(y)
            if is_ground(x) and is_ground(y):
                if cmps[q.fn](x, y): yield self.one
                return            # failure
            else:
                raise InstFault(f'query mode not supported: {q}')

        elif q.fn == 'is':
            for _ in self.builtins(q):
                yield self.one
            return

        else:
            for x, ground in self._candidates(q):
                v = self.chart[x]
                if was is not None and x == was[0]:
                    v = was[1]
                    if v == self.zero: continue
                if not ground: x = fresh(x)
                for _ in unify(x, q):
                    yield v
