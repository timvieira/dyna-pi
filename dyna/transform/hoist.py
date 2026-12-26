"""
Proposing parameters for the hoisting transformations (`Slash` and `LCT`).

Choosing one subgoal (or none) in every rule gives exponentially many position vectors.  Hoisting lowers the
degree when some variable of the hoisted item travels up the spine untouched, because abbreviation can then drop
it.  So we choose a variable to carry and read the positions off: the variable sits in only one subgoal of each
rule that carries it.
"""
from dyna.program import Program
from dyna.term import NoDupsSet, Term, Var, covers, fresh, same, snap, unifies


def _leaves(t, path=()):
    "All (path, variable) occurrences in `t`."
    t = snap(t)
    if isinstance(t, Var):
        yield path, t
    elif isinstance(t, Term):
        for k, a in enumerate(t.args):
            yield from _leaves(a, path + (k,))


def _at(t, path):
    "Subterm of `t` at `path`; a variable met on the way stands for everything below it."
    for k in path:
        t = snap(t)
        if isinstance(t, Var): return t
        if not isinstance(t, Term) or k >= len(t.args): return None
        t = t.args[k]
    return snap(t)


def _slots(p, r, x):
    "Subgoals of `r` that `Slash` accepts for the divisor `x`."
    return [j for j, b in enumerate(r.body)
            if not p.is_const(b) and not p.is_builtin(b) and (not unifies(x, b) or covers(x, b))]


def _carry(r, b, path):
    """Place in the head of the variable that `b` holds at `path`: None if it is not carried, () if it is summed
    out here, and (place,) otherwise."""
    v = _at(b, path)
    if not isinstance(v, Var): return None
    if sum(u is v for y in r.body for _, u in _leaves(y)) != 1: return None
    hs = [h for h, u in _leaves(r.head) if u is v]
    return None if len(hs) > 1 else tuple(hs)


def _close(p, x, q, through_x):
    "Follow the variable at place `q` of `x` up through the rules of `p`; return {rule index: subgoal index}."
    places = [(x, q)]; positions = {}
    changed = True
    while changed:
        changed = False
        for i, r in enumerate(p):
            if i in positions or (not through_x and unifies(x, r.head)): continue
            for j in _slots(p, r, x):
                hs = next((hs for y, path in places if unifies(fresh(y), r.body[j])
                           for hs in [_carry(r, r.body[j], path)] if hs is not None), None)
                if hs is None: continue
                positions[i] = j
                places.extend((r.head, h) for h in hs)
                changed = True
                break
    return positions


def is_range_restricted(p):
    "Does every variable in the head of each rule also occur in its body?"
    return all({v for _, v in _leaves(r.head)} <= {v for b in r.body for _, v in _leaves(b)} for r in p)


def hoist_proposals(p):
    """Yield (x, positions) such that some variable of `x` is carried along the spine.

    There are at most two proposals per variable occurrence of a subgoal: the spine may, or may not, pass
    through `x` again.  This is a heuristic: a useful choice of parameters can be missed."""
    divisors = NoDupsSet([fresh(b) for r in p for b in r.body if not p.is_const(b) and not p.is_builtin(b)], same)
    for x in divisors.xs:
        x = fresh(x); seen = set()
        for q, _ in _leaves(x):
            for through_x in (False, True):
                positions = _close(p, x, q, through_x)
                key = frozenset(positions.items())
                if positions and key not in seen:
                    seen.add(key)
                    yield x, positions


def _inline(q, keep, max_size):
    "Eliminate rules one at a time while `keep(q, r)` is false and the rule's head is neither an output nor in its body."
    changed = True
    while changed:
        changed = False
        for i, r in enumerate(q):
            if q.is_output(r.head) or keep(q, r) or any(unifies(fresh(b), r.head) for b in r.body): continue
            q = q.elim(i).prune_fast()             # `prune` is most of the cost of hoisting; leave it to the end
            if len(q) > max_size: return None
            changed = True
            break
    return q


def _infinities(p):
    return sum(1 for r in p for b in r.body if p.is_const(b) and str(b) in ('inf', '∞'))


def _is_renaming(q, r):
    "Is `r` the only definition of its head, with at most one subgoal?"
    return len(r.body) <= 1 and sum(unifies(fresh(s.head), r.head) for s in q) == 1


def tidy(p, max_size=60):
    """Abbreviate `p` and inline the renaming rules that this makes.  Returns a program without history, or None
    when the result has more than `max_size` rules or the inferred types overlap."""
    try:
        q = p.abbreviate().prune()
    except AssertionError:                # the inferred types overlap
        return
    # `abbreviate` declares `$bound` as an input; its rules no longer mention it
    if any(isinstance(b, Term) and b.fn in ('$bound', '$free') for r in q for b in r.body): return
    # When type analysis truncates a list, abbreviation can drop an argument that the value does depend on.  The
    # sum over the dropped argument then shows up as a new factor of infinity.
    if _infinities(q) > _infinities(p): return
    try:
        q = _inline(p.spawn(list(q.rules)), lambda q, r: not _is_renaming(q, r), max_size)
    except AssertionError:                # e.g., a rule that cannot be eliminated linearly
        return
    return q and q.prune_fast().reset_transform_history()


def hoist(p, x, positions, lct=False, max_size=60):
    """Hoist, then clean up, so that the gain shows in the degree.  Returns a program without history, or None.

    The original items are recovered by non-recursive rules, which we inline.  Abbreviation then drops the
    variables that were carried."""
    if len(p) > max_size: return
    try:
        q = p.lct(positions) if lct else p.slash(x, positions)
        new = {q.slash_fn, q.other_fn}
        q = _inline(q.elim(0).prune(), lambda q, r: r.head.fn in new, max_size)
    except AssertionError:                # e.g., a rule that cannot be eliminated linearly
        return
    return q and tidy(p.spawn(list(q.rules)), max_size)
