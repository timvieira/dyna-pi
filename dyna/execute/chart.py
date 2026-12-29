"""
The chart of a solver: a dictionary from items to values, with indexes for looking up subgoals.
"""
from dyna.term import Term, bind, fresh, is_ground, is_var, match_ground, snap, undo


def relation(x):
    "The signature of `x`, or None if `x` can match terms of any relation, as `X` and `F(1)` do."
    x = snap(x)
    return x.signature if isinstance(x, Term) and not is_var(x.fn) else None


class Chart(dict):
    """Items and their values.  An item may have variables.  Then nobody may bind them, so use canonical items.

    A subgoal such as `f(1,Y)` asks for the items `f(1,_)`.  The first time that somebody asks for `f` with the first
    argument known, we make an index for that: a dictionary from first arguments to items.  From then on, new items
    are added to it.  Items with variables are not in the indexes, since they can match many arguments.
    """

    def __init__(self):
        super().__init__()
        self.reindex()

    def reindex(self):
        "Start over with the indexes.  A timeout can interrupt us in the middle of an update, so call this afterwards."
        self.ground = {}     # {relation: [item]}
        self.open = {}       # {relation: [item]}, the items that have variables
        self.index = {}      # {relation: {positions: {arguments at these positions: [item]}}}
        for item in self: self._add(item)

    def __setitem__(self, item, v):
        new = item not in self
        super().__setitem__(item, v)
        if new: self._add(item)

    def _add(self, item):
        k = relation(item)
        if is_ground(item):
            self.ground.setdefault(k, []).append(item)
            for m, ix in self.index.get(k, {}).items():
                ix.setdefault(tuple([item.args[i] for i in m]), []).append(item)
        else:
            self.open.setdefault(k, []).append(item)

    def lookup(self, q, was=None):
        """Match the subgoal `q` against the chart.  Yields the value of each item that matches, while the variables are bound.

        With `was = (item, value)`, that item has this value.  If the value is None, it is not there."""
        q = snap(q)
        k = relation(q)
        item, value = was or (None, None)
        trail = []
        try:
            if k is None:
                for x in [x for xs in self.ground.values() for x in xs]:
                    if match_ground(q, x, trail):
                        v = value if x == item else self[x]
                        if v is not None: yield v
                    undo(trail)
            else:
                # The arguments that are known are in the index.  So we only have to match the others.
                args = q.args
                known, rest = [], []
                for i, x in enumerate(args): (known if is_ground(x) else rest).append(i)
                for x in self._candidates(k, tuple(known)).get(tuple([args[i] for i in known]), ()):
                    y = x.args
                    for i in rest:
                        if not match_ground(args[i], y[i], trail): break
                    else:
                        v = value if x == item else self[x]
                        if v is not None: yield v
                    undo(trail)

            for r in list(self.open) if k is None else (k, None):
                for x in self.open.get(r, ()):
                    if bind(fresh(x), q, trail):
                        v = value if x == item else self[x]
                        if v is not None: yield v
                    undo(trail)
        finally:
            undo(trail)

    def _candidates(self, k, m):
        "The index of the relation `k` for the positions `m`."
        indexes = self.index.setdefault(k, {})
        if m not in indexes:
            indexes[m] = ix = {}
            for x in self.ground.get(k, ()):
                ix.setdefault(tuple([x.args[i] for i in m]), []).append(x)
        return indexes[m]
