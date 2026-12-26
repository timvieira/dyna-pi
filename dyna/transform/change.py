"""
Change of items: store the facts of a relation under other names and arguments.
"""
from itertools import combinations, product

from dyna import Derivation, Program, Rule, Subst, Term, TransformedProgram, Var, covers, fresh, term_vars, unifies

inf = float('inf')


class ChangeItems(TransformedProgram):
    """
    Replace items according to *views*, which are rules of the form

        old(pattern) += new(args).

    By hand: wherever an atom matches the left side of a view, write the right side.  If an atom may match several
    views, write one rule for each choice.  The views stay in the program as recovery rules, so `old` can still be
    asked for, and pruning removes them when nobody does.

    Examples (one view each, unless noted)

        f([X|Xs],Y) += g(X,Xs,Y).                 a constructor that is always there
        f(X,0)      += g(X).                      an argument that is always, or only ever used as, a constant
        f(a,X) += fa(X).   f(b,X) += fb(X).       one relation for each constant
        f(X) += h(1,X).    g(X,Y) += h(2,X,Y).    one relation for several, with a tag
        f(X,X,Y)    += g(Y).                      arguments that the value of the item does not depend on

    The transformation refuses (ValueError) unless

      1. The left sides do not overlap, so an item has one new name, and neither do the right sides, so a new item
         stands for one old item.  The new names are not in use, and inputs keep their names.

      2. For each relation, the views cover either every fact that its rules can derive (`up`), or every item that
         the rules and the outputs ask for (`down`).  Both are checked one rule at a time, by induction: assume it of
         the body and show it for the head, or the other way around.  In a `down` relation, items that no view covers
         are lost, as they are when we prune.

      3. An argument that a view drops is a variable that no rule restricts.
    """

    def __init__(self, program, views):
        if isinstance(views, str): views = Program(views)
        self.views = views = list(views)
        self._check_views(program)

        self._by_sig = {}
        for v in views:
            self._by_sig.setdefault(v.head.signature, []).append(v)

        # Prefer `up`, which loses nothing.
        up = set(self._by_sig)
        while True:
            try:
                new = [(i, *x) for i, r in enumerate(program) for x in self._rewrite(program, r, up)]
                break
            except _NotCovered as e:
                up.remove(e.sig)
        self.up = up
        self.down = down = set(self._by_sig) - up
        for r in program.outputs or ():
            for x in r:
                self._view_of(x, down, 'an output')
        if down and program.outputs is None:
            raise ValueError(f'the views do not cover the facts of {_names(down)}, and no outputs are declared')

        self._recovery = range(len(views))
        self._origin = {}      # index of a new rule -> (index of the old rule, the old rule in the same variables)
        self._copies = {}      # index of an old rule -> indices of the new rules
        rules = list(views)
        for i, old, r in new:
            self._origin[len(rules)] = i, old
            self._copies.setdefault(i, []).append(len(rules))
            rules.append(r)
        super().__init__(f'ChangeItems({"; ".join(map(_show, views))})', program, rules)

    def _check_views(self, program):
        used = {x.signature for r in program for x in r if isinstance(x, Term)}
        for decl in (program.inputs, program.outputs):
            used |= {x.signature for r in decl or () for x in r if isinstance(x, Term)}
        inputs = {r.head.signature for r in program.inputs or ()}
        for v in self.views:
            if len(v.body) != 1 or not isinstance(v.head, Term) or not isinstance(v.body[0], Term):
                raise ValueError(f'a view has the form `old += new`: {_show(v)}')
            if v.head.signature in inputs or program.is_builtin(v.head):
                raise ValueError(f'an input must keep its name: {_show(v)}')
            if v.body[0].signature in used or program.is_builtin(v.body[0]):
                raise ValueError(f'the new name is in use: {_show(v)}')
            if not set(term_vars(v.body)) <= set(term_vars(v.head)):
                raise ValueError(f'a new argument is not determined by the old ones: {_show(v)}')
        for v, w in combinations(self.views, 2):
            w = fresh(w)
            if unifies(v.head, w.head) or unifies(v.body[0], w.body[0]):
                raise ValueError(f'views overlap: {_show(v)}; {_show(w)}')

    def _view_of(self, x, sigs, where):
        "The view that covers item `x`, if its relation is in `sigs`."
        if not isinstance(x, Term) or x.signature not in sigs: return
        for v in self._by_sig[x.signature]:
            if covers(v.head, x): return fresh(v)
        raise ValueError(f'no view covers `{_show(x)}` in {where}')

    def _rewrite(self, program, r, up):
        "The new rules for `r`, each with the instance of `r` that it stands for."
        r = fresh(r)
        atoms = [r.head, *r.body]
        viewed = [isinstance(x, Term) and x.signature in self._by_sig for x in atoms]
        # We may assume that the facts of `up` relations in the body are covered, and the head if it is `down`.
        assume = [k for k, x in enumerate(atoms) if viewed[k] and (x.signature in up) == (k > 0)]

        for choice in product(*(self._by_sig[atoms[k].signature] for k in assume)):
            s = Subst()
            view = {}
            for k, v in zip(assume, choice):
                view[k] = v = fresh(v)
                s = s.mgu(v.head, atoms[k])
                if s is Subst.FAIL: break
            if s is Subst.FAIL: continue

            old = [s(x) for x in atoms]
            new = list(old)
            for k, x in enumerate(old):
                if not viewed[k]: continue
                if k in view:
                    head, body = s(view[k].head), s(view[k].body[0])
                else:
                    try:
                        v = self._view_of(x, self._by_sig, f'`{_show(r)}`')
                    except ValueError:
                        if k == 0: raise _NotCovered(x.signature) from None
                        raise
                    m = Subst().cover(v.head, x)
                    head, body = m(v.head), m(v.body[0])
                assert head == x
                new[k] = body

            if viewed[0]: self._check_dropped(r, old[0], new)

            # Correct the multiplicity if a local variable was dropped from the body.
            if not set(term_vars(old[1:])) <= set(term_vars(new)) | set(term_vars(old[0])):
                m = program.Semiring.multiple(inf)
                if m != program.Semiring.one: new.append(m)

            yield Rule(*old), Rule(*new)

    def _check_dropped(self, r, head, new):
        "Is the value of `head` the same for all values of the arguments that its view drops?"
        v = self._view_of(head, self._by_sig, f'`{_show(r)}`')
        m = Subst().cover(v.head, head)
        dropped = [m(x) for x in term_vars(v.head) if x not in term_vars(v.body)]
        if (not all(isinstance(x, Var) for x in dropped) or len(set(dropped)) < len(dropped)
                or not set(dropped).isdisjoint(term_vars(new))):
            raise ValueError(f'the view `{_show(v)}` drops an argument that matters in `{_show(r)}`')

    #___________________________________________________________________________
    # Derivation mappings

    def transform(self, d):
        return Derivation.map(d, self._transform_node)

    def _transform_node(self, n):
        d = self._stored(n)
        for i in self._recovery:       # present the new item as the old one
            if covers(self.views[i].head, n.head) and covers(self.views[i].body[0], d.head):
                return self.d(i)(n.head, d)
        return d

    def _stored(self, n):
        "The derivation of the new item that stands for `n.head`."
        if Derivation.base(n): return n
        for i in self._copies.get(n.i, ()):
            old, new = self._origin[i][1], self.rules[i]
            s = _cover(old, n.r)
            if s is Subst.FAIL: continue
            return self.d(i)(s(new.head), *map(self._stored, n.body), *new.body[len(old.body):])
        raise ValueError(f'no view covers an item in this derivation of `{n.head}`')

    def untransform(self, d):
        return Derivation.map(d, lambda n: self._original(n, n.head))

    def _original(self, n, head):
        "The derivation of the old item `head` that `n` stands for."
        if Derivation.base(n): return n
        if n.i in self._recovery: return self._original(n.body[0], head)
        i, old = self._origin[n.i]
        s = _cover(Rule(old.head, *self.rules[n.i]), Rule(head, *n.r))    # the old head has the dropped arguments
        assert s is not Subst.FAIL
        return self.parent.d(i)(head, *(self._original(b, s(x)) for x, b in zip(old.body, n.body)))

    def compute_measure(self, M):
        "Fold-unfold safety measure. A new rule counts as much as the old one, and a recovery rule counts zero."
        m = M(self.parent)
        return M.safety([M.Interval(0, 0) for _ in self._recovery]
                        + [m.m[self._origin[i][0]] for i in range(len(self.views), len(self))], self, m._safe)


class _NotCovered(Exception):
    def __init__(self, sig):
        super().__init__(sig)
        self.sig = sig


def _show(x):
    return x.__repr__(color=False) if isinstance(x, Term) else repr(x)


def _names(sigs):
    return ', '.join(sorted(f'{f}/{n}' for f, n in sigs))


def _cover(x, y):
    "Match rule `x` to its instance `y`, atom by atom."
    s = Subst()
    for a, b in zip(x, y):
        s = s.cover(a, b)
        if s is Subst.FAIL: break
    return s
