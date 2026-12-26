"""
Hoisting by writing down a recursive definition.

A proposal picks a rule and splits its body into the subgoals to factor out and the rest.  The rest starts a new
recursive relation, and climbing the recursion extends it.  A variable that only rides along is left out of the new
relation from the start, so there is no temporary increase in degree and nothing to abbreviate.

  climb up   (what `Slash` finds):  f(..) += S * h(..)      where h starts in a base rule and follows f upward
  climb down (what `LCT` finds):    y(..) += other(f) * g(..)  where g starts at a use of f and follows f downward
"""
from dyna.rule import Rule
from dyna.term import Term, Var, fresh, snap, term_vars, unifies


def _key(t): return (t.fn, t.arity)

def _vars(ts):
    out = []
    for t in ts:
        for v in term_vars(t):
            if not any(v is u for u in out): out.append(v)
    return out

def _in(v, vs): return any(v is u for u in vs)

def _args(t): return [snap(a) for a in t.args]

def _places(v, t): return [k for k, a in enumerate(_args(t)) if a is v]

def _item(p, b): return isinstance(b, Term) and not p.is_const(b) and not p.is_builtin(b) and not p.is_exogenous(b)

def _occurs(v, t): return _in(v, _vars([t]))

def _simple(v, t):
    "The place of `v` in `t` if it is a whole argument and occurs once, else None."
    ks = _places(v, t)
    if len(ks) != 1: return None
    if any(_occurs(v, a) for k, a in enumerate(_args(t)) if k != ks[0] and isinstance(a, Term)): return None
    return ks[0]


class Definition:
    """A generated program and the pieces needed to check it."""
    def __init__(self, program, new, source, steps, kind):
        self.program = program; self.new = new; self.source = source; self.steps = steps; self.kind = kind


def _thread(steps, start, params):
    """How each parameter travels.  `start` is the item where the spine starts, `steps` lists (item before, item after,
    rest).  Return {parameter: {functor: place}} for the parameters that never change."""
    const = {}
    for v in params:
        k = _simple(v, start)
        ks = [k] if k is not None else _places(v, start)      # `v` may occur twice where the spine starts
        for k in ks:
            place = {_key(start): k}; ok = True; todo = True
            while todo and ok:
                todo = False
                for a, b, _ in steps:
                    if _key(a) not in place: continue
                    u = _args(a)[place[_key(a)]]
                    if not isinstance(u, Var): ok = False; break
                    js = _places(u, b)
                    if _key(b) in place:
                        if place[_key(b)] not in js: ok = False; break
                    elif len(js) >= 1: place[_key(b)] = js[0]; todo = True
                    else: ok = False; break
            if ok: const[v] = place; break
    return const


def _relation(p, steps, start, params, rests0):
    """Decide the arguments of the new relation.  Return a function from an item to the new relation's atom, given
    the names that the parameters have at that point."""
    const = _thread(steps, start, params)
    drop = {}                       # functor -> places whose variable is never used on the spine
    for v, place in const.items():
        used = any(_occurs(v, t) for t in rests0) or len(_places(v, start)) != 1 or _simple(v, start) is None
        for a, b, rest in steps:
            if _key(a) not in place: continue
            u = _args(a)[place[_key(a)]]
            if any(_occurs(u, t) for t in rest) or _simple(u, a) is None or _simple(u, b) is None: used = True
        if not used:
            for f, k in place.items(): drop.setdefault(f, set()).add(k)
    extra = [v for v in params if v not in const]     # these change along the spine: carry the original value too
    names = {}
    def atom(item, values):
        f = _key(item)
        if f not in names: names[f] = p.gen_functor('$h')
        return Term(names[f], *[a for k, a in enumerate(_args(item)) if k not in drop.get(f, ())], *[values[v] for v in extra])
    return atom, extra, const


def climb_up(p, i, S, follow, only_self=False):
    """Factor the subgoals `S` out of rule `i`, and follow the variable `follow` of `S` up the recursion."""
    r = p.rules[i]; S = tuple(S)
    if not isinstance(r.head, Term) or not S: return
    rest0 = [b for j, b in enumerate(r.body) if j not in S]; prod = [r.body[j] for j in S]
    if _occurs(follow, Term('$', *rest0)): return
    k0 = _simple(follow, r.head)
    if k0 is None: return
    # follow the variable: which subgoal of which rule carries it
    track = {_key(r.head): k0}; sel = {}; todo = True
    while todo:
        todo = False
        for m, q in enumerate(p):
            if m == i or m in sel: continue
            for j, b in enumerate(q.body):
                if not _item(p, b) or _key(b) not in track: continue
                v = _args(b)[track[_key(b)]]
                if not isinstance(v, Var) or sum(_occurs(v, c) for c in q.body) != 1: continue
                k = _simple(v, q.head)
                if k is None: continue
                if only_self and _key(q.head) != _key(r.head): continue
                if track.setdefault(_key(q.head), k) != k: continue
                sel[m] = j; todo = True; break
    if not sel: return
    steps = [(q.body[j], q.head, [c for l, c in enumerate(q.body) if l != j]) for m, j in sel.items() for q in [p.rules[m]]]
    S_vars = _vars(prod); outside = _vars([r.head, *rest0])
    params = [v for v in S_vars if _in(v, outside)]
    atom, extra, const = _relation(p, steps, r.head, params, rest0)
    new = [Rule(atom(r.head, {v: v for v in extra}), *rest0)]
    for a, b, rest in steps:
        vals = {v: Var('P') for v in extra}
        new.append(Rule(atom(b, vals), *rest, atom(a, vals)))
    fs = {_key(r.head)} | {_key(b) for _, b, _ in steps}
    # other: what is derived without passing through rule i
    other = {}
    def oth(t):
        if _key(t) not in other: other[_key(t)] = p.gen_functor('$o')
        return Term(other[_key(t)], *t.args)
    rules = []; o_rules = []
    for m, q in enumerate(p):
        if m == i: continue
        if m in sel: o_rules.append((oth(q.head), m, sel[m]))
        elif isinstance(q.head, Term) and _key(q.head) in fs: rules.append(Rule(oth(q.head), *q.body))
        else: rules.append(q)
    for h, m, j in o_rules:
        q = p.rules[m]; b = q.body[j]
        rules.append(Rule(h, *[oth(c) if l == j else c for l, c in enumerate(q.body)]))
    rec = []
    for f in fs:
        h = Term(f[0], *[Var('A') for _ in range(f[1])])
        # the factored subgoals, with each constant parameter read off from its place in the head
        sub = {}
        for v in S_vars: sub[v] = Var('B')
        for v, place in const.items():
            if f in place: sub[v] = h.args[place[f]]
        def ren(t):
            t = snap(t)
            if isinstance(t, Var): return sub[t]
            return Term(t.fn, *[ren(a) for a in t.args]) if isinstance(t, Term) else t
        rec.append(Rule(h, *[ren(b) for b in prod], atom(h, {v: sub[v] for v in extra})))
        rec.append(Rule(h, oth(h)))
    return _finish(p, [fresh(z) for z in (*rules, *new, *rec)], 'up')


def climb_down(p, i, j, follow):
    """Start at subgoal `j` of rule `i`, and follow the variable `follow` of its head down the recursion."""
    r = p.rules[i]; b0 = r.body[j]
    if not _item(p, b0): return
    k0 = _simple(follow, b0)
    if k0 is None or not _occurs(follow, r.head): return
    if sum(_occurs(follow, c) for c in r.body) != 1: return
    track = {_key(b0): k0}; sel = {}; todo = True
    while todo:
        todo = False
        for m, q in enumerate(p):
            if m == i or m in sel or not isinstance(q.head, Term) or _key(q.head) not in track: continue
            v = _args(q.head)[track[_key(q.head)]]
            if not isinstance(v, Var): continue
            js = [l for l, c in enumerate(q.body) if _occurs(v, c)]
            if len(js) != 1 or not _item(p, q.body[js[0]]): continue
            c = q.body[js[0]]; k = _simple(v, c)
            if k is None or _simple(v, q.head) is None: continue
            if track.setdefault(_key(c), k) != k: continue
            sel[m] = js[0]; todo = True
    if not sel: return
    steps = [(q.head, q.body[l], [c for n, c in enumerate(q.body) if n != l]) for m, l in sel.items() for q in [p.rules[m]]]
    rest0 = [c for n, c in enumerate(r.body) if n != j]
    params = _vars([r.head])
    atom, extra, const = _relation(p, steps, b0, params, rest0)
    new = [Rule(atom(b0, {v: v for v in extra}), *rest0)]
    for a, b, rest in steps:
        vals = {v: Var('P') for v in extra}
        new.append(Rule(atom(b, vals), *rest, atom(a, vals)))
    fs = {_key(b0)} | {_key(b) for _, b, _ in steps}
    rules = [q for m, q in enumerate(p) if m != i]
    top = []
    for m, q in enumerate(p):       # the spine ends at a rule that was not selected
        if m in sel or not isinstance(q.head, Term) or _key(q.head) not in fs: continue
        sub = {v: Var('B') for v in params}
        for v, place in const.items():
            if _key(q.head) in place: sub[v] = _args(q.head)[place[_key(q.head)]]
        def ren(t):
            t = snap(t)
            if isinstance(t, Var): return sub[t]
            return Term(t.fn, *[ren(a) for a in t.args]) if isinstance(t, Term) else t
        top.append(Rule(ren(r.head), *q.body, atom(q.head, {v: sub[v] for v in extra})))
    return _finish(p, [fresh(z) for z in (*rules, *new, *top)], 'down')


def _finish(p, rules, kind):
    return p.spawn(rules).prune_fast().reset_transform_history()


def _inline(q, p, max_size=60):
    "Eliminate the rules of non-recursive items that `p` defines, when that keeps the program small."
    old = {_key(r.head) for r in p if isinstance(r.head, Term)}; changed = True
    while changed:
        changed = False
        for i, r in enumerate(q):
            if q.is_output(r.head) or _key(r.head) not in old or not any(isinstance(b, Term) and str(b.fn).startswith('$h') for b in r.body): continue
            f = _key(r.head)
            if any(unifies(fresh(b), fresh(s.head)) for s in q if _key(s.head) == f for b in s.body if isinstance(b, Term)): continue
            q = q.elim(i).prune_fast()
            if len(q) > max_size: return
            changed = True
            break
    return q.reset_transform_history()


def definitions(p, inline=False):
    """Yield (proposal, job).  Each job returns a program, or None if the proposal does not apply.  With `inline`, there
    is a second job for each proposal, which also inlines the rules that recover the original items."""
    for i, r in enumerate(p):
        if not isinstance(r.head, Term): continue
        for v in _vars([r.head]):
            S = tuple(j for j, b in enumerate(r.body) if _occurs(v, b))
            if not S: continue
            jobs = []
            if not any(p.is_builtin(r.body[j]) for j in S):
                for o in (False, True):
                    jobs.append((('up', i, S, str(v), o), lambda i=i, S=S, v=v, o=o: climb_up(p, i, S, v, o)))
            if len(S) == 1:
                jobs.append((('down', i, S, str(v)), lambda i=i, S=S, v=v: climb_down(p, i, S[0], v)))
            for key, job in jobs:
                yield key, job
                if inline:
                    def inlined(job=job):
                        q = job()
                        return q and _inline(q, p)
                    yield (*key, 'inline'), inlined
