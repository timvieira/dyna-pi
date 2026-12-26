"""
Bottom-up pruning keeps the meaning of every item, so it composes with define, unfold and fold. Pruning by demand does
not, and the safety measure says so. Both map derivations.
"""
import random

import pytest

from dyna import Derivation, Program, fresh, unifies
from dyna.derivations import Product
from dyna.analyze.dead import Prune
from dyna.transform.measure import make_smt_measure


def rename(p, names):
    """
    Store the items `old(pattern)` as `new(args)`, for each rule `new(args) += old(pattern)` in `names`: define `new`,
    unfold each definition once, and fold everywhere else.
    """
    names = list(Program(names))
    root = p.define(names)
    q = root
    for d in names:
        i = next(i for i, r in enumerate(q) if r.same(d))
        q = q.unfold(i, 0, defs=root)

    def step(q):
        for r in q:
            if any(unifies(r.head, fresh(d.body[0])) for d in names): continue    # a rule for an old item
            for d in names:
                for t in r.folds_by(d):
                    for new in q.folds_by(r=t, js=t.j, defs=root):
                        if new.partially_safe: return new

    while (new := step(q)) is not None:
        q = new
    return q


RENAME = {
    # every fact of `f` has a pair in it
    'constructor': ("""
    f(p(X,Z),Y) += e(X,Y) * f(p(Z,X),Y).
    f(p(X,b),Y) += c(X,Y).
    goal += f(P,Y) * w(Y).
    inputs: e(_,_); c(_,_); w(_).
    outputs: goal.
    """, 'g(X,Z,Y) += f(p(X,Z),Y).', """
    e(a,1) += 0.5. e(b,1) += 0.25. c(a,1) += 3. c(b,1) += 7. w(1) += 11.
    """, """
    g(X,Z,Y) += e(X,Y) * g(Z,X,Y).
    g(X,b,Y) += c(X,Y).
    goal += g(X,Z,Y) * w(Y).
    """),
    # `f` has other facts, but nobody asks for them. The definition gives this use a name of its own
    'constant': ("""
    f(X,Y) += e(X,Z) * f(Z,Y).
    f(X,Y) += c(X,Y).
    goal += f(X,0) * w(X).
    inputs: e(_,_); c(_,_); w(_).
    outputs: goal.
    """, 'g(X) += f(X,0).', """
    e(1,2) += 0.5. e(2,1) += 0.25. c(1,0) += 3. c(2,0) += 5. c(1,1) += 7. w(1) += 2.
    """, """
    g(X) += e(X,Z) * g(Z).
    g(X) += c(X,0).
    goal += g(X) * w(X).
    """),
    'split': ("""
    f(S,X) += e(X,Z) * f(S,Z).
    f(a,X) += c(X).
    f(b,X) += c(X) * c(X).
    goal += f(S,0) * f(b,1).
    inputs: e(_,_); c(_).
    outputs: goal.
    """, 'fa(X) += f(a,X). fb(X) += f(b,X).', """
    e(0,1) += 0.5. e(1,0) += 0.25. c(0) += 3. c(1) += 5.
    """, """
    fa(X) += e(X,Z) * fa(Z).
    fb(X) += e(X,Z) * fb(Z).
    fa(X) += c(X).
    fb(X) += c(X) * c(X).
    goal += fa(0) * fb(1).
    goal += fb(0) * fb(1).
    """),
    'join': ("""
    f(X) += e(X,Z) * k(Z).
    k(X) += e(X,Z) * f(Z).
    f(X) += c(X).
    goal += f(0) * k(1).
    inputs: e(_,_); c(_).
    outputs: goal.
    """, 'h(f,X) += f(X). h(k,X) += k(X).', """
    e(0,1) += 0.5. e(1,0) += 0.25. c(0) += 3. c(1) += 5.
    """, """
    h(f,X) += e(X,Z) * h(k,Z).
    h(k,X) += e(X,Z) * h(f,Z).
    h(f,X) += c(X).
    goal += h(f,0) * h(k,1).
    """),
}


@pytest.mark.parametrize('name', RENAME)
def test_rename_items(name):
    "Specialize, then define, unfold and fold."
    src, names, data, want = RENAME[name]
    p, data = Program(src), Program(data)
    q = rename(p.prune_bottom_up(), names)
    q.prune_fast().assert_equal(want)
    assert make_smt_measure(p)(q).is_safe()
    (q + data).solve().user_query('goal').assert_equal((p + data).solve().user_query('goal'))


def leaves(d):
    if isinstance(d, (tuple, Product)): return [x for y in d for x in leaves(y)]
    return [str(d)] if Derivation.base(d) else leaves(d.body)


@pytest.mark.parametrize('prune', ['prune_bottom_up', 'prune', 'prune_fast', 'prune_very_fast'])
@pytest.mark.parametrize('name', RENAME)
def test_derivations(name, prune):
    src, _, data, _ = RENAME[name]
    dead = 'junk += f(X). f(X,Y) += never(X,Y). f(X) += never(X). never(X) += never(X). never(X,Y) += never(X,Y).'
    p = Program(src) + Program(data) + Program(dead)
    p = Program(list(p), inputs='', outputs='goal.')
    q = getattr(p, prune)()
    assert q != p
    old, new = [set(x.derivations(5, 'goal')) for x in (p, q)]
    assert old and len(old) == len(new)
    for d in old:
        e = p.Transform(d, q)
        assert e in new and sorted(leaves(e)) == sorted(leaves(d))
        assert q.Transform(e, p) == d


STALE = """
f(X) += c(X).
d(X) += f(X) * w(X).
goal += d(0).
goal += f(1) * w(1) * v(1).
inputs: c(_); w(_); v(_).
outputs: goal.
"""
STALE_DATA = 'c(0) += 3. c(1) += 5. w(0) += 7. w(1) += 11. v(1) += 2.'


def test_demand_changes_what_a_name_means():
    # Only d(0) is needed, so pruning by demand removes d(1).  The old definition would call for it.
    p, data = Program(STALE), Program(STALE_DATA)
    q = p.prune()
    [bad] = q.folds_by('goal += d(1) * v(1).', js=0, defs=p)
    (bad + data).solve().user_query('goal').assert_equal('goal += 21.')            # should be 131
    assert not make_smt_measure(p)(bad).is_safe()

    # Pruning only what can never fire leaves every item alone
    q = p.prune_bottom_up()
    [good] = q.folds_by('goal += d(1) * v(1).', js=0, defs=p)
    (good + data).solve().user_query('goal').assert_equal('goal += 131.')
    assert make_smt_measure(p)(good).is_safe()


def test_exact_prune_keeps_every_item():
    p, data = Program(STALE), Program(STALE_DATA)
    p = p.define('late(X) += d(X) * f(X). dead(X) += never(X). ')
    q = p.prune_bottom_up()
    assert len(q) < len(p)
    for x in ['f(_)', 'd(_)', 'late(_)', 'goal']:
        (q + data).solve().user_query(x).assert_equal((p + data).solve().user_query(x))


#_______________________________________________________________________________
# Random sequences of steps

def random_program(rng):
    "Not recursive and range restricted, so that every value is finite."
    def call(names): return f'{rng.choice(names)}({rng.choice("XXY01")})'
    rules = []
    for i, f in enumerate('fgh'):
        for _ in range(rng.randint(1, 2)):
            body = [call('cd' + 'fgh'[:i] * 2) for _ in range(rng.randint(1, 3))]
            head = rng.choice([x for x in 'XXY' if any(f'({x})' in b for b in body)] + ['0', '1'])
            rules.append(f'{f}({head}) += {" * ".join(body)}.')
    for _ in range(rng.randint(1, 3)):
        rules.append(f'goal += {" * ".join(call("fghcd") for _ in range(rng.randint(1, 3)))}.')
    return Program(' '.join(rules) + ' inputs: c(_); d(_). outputs: goal.')


def random_step(rng, p, defs):
    kind = rng.choice(['prune', 'prune_bottom_up', 'prune_fast', 'unfold', 'unfold', 'unfold', 'fold', 'fold', 'fold', 'fold'])
    if kind.startswith('prune'): return getattr(p, kind)()
    defs = rng.choice(defs)
    if kind == 'unfold':
        ijs = [(i, j) for i, r in enumerate(p) for j, b in enumerate(r.body) if getattr(b, 'fn', None) in ('f', 'g', 'h')]
        if not ijs: return p
        i, j = rng.choice(ijs)
        return p.unfold(i, j, defs=defs) if defs.safe_inline(p.rules[i].body[j]) else p
    ts = [(i, t) for i, r in enumerate(p) for d in defs for t in sorted(r.folds_by(d), key=str) if d.head.fn != 'goal']
    if not ts: return p
    i, t = rng.choice(ts)
    new = [q for q in p.folds_by(r=t, js=t.j, defs=defs) if q.partially_safe]
    return rng.choice(new) if new else p


def random_sequence(seed, n=7):
    "A sequence of safe steps, and whether the output kept its value"
    rng = random.Random(seed)
    p = random_program(rng)
    data = Program('c(0) += 2. c(1) += 3. d(0) += 5. d(1) += 7.')
    m = make_smt_measure(p)
    seq = [p]
    for _ in range(n):
        q = random_step(rng, seq[-1], seq)
        if q is seq[-1] or not m(q).is_safe(): continue
        seq.append(q)
    want, have = [(x + data).solve().user_query('goal') for x in (p, seq[-1])]
    return seq, want.metric(have) < 1e-6


def test_random_sequences():
    pruned = 0
    for seed in range(150):
        seq, ok = random_sequence(seed)
        assert ok, seq
        pruned += any(type(x).__name__ == 'Prune' for x in seq[:-1])
    assert pruned > 20      # it does not only accept a prune as the last step


def test_random_sequences_can_find_the_mistake(monkeypatch):
    "What if pruning by demand had a measure too?"
    exact = Prune.compute_measure

    def always(self, M):
        monkeypatch.setattr(self, 'exact', True)
        return exact(self, M)
    monkeypatch.setattr(Prune, 'compute_measure', always)
    assert not all(random_sequence(seed)[1] for seed in range(300))
