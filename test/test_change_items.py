import random

import pytest

from dyna import Derivation, Program
from dyna.derivations import Product
from dyna.transform.measure import make_smt_measure


def derivations(p, x, T=6):
    return list(p.derivations(T, x))


def check(src, views, data, want, up=(), down=(), T=6):
    "Rules (after pruning), values, derivations and measures."
    p = Program(src)
    q = p.change_items(views)
    assert {f for f, _ in q.up} == set(up) and {f for f, _ in q.down} == set(down)
    q.prune_fast().assert_equal(want)

    queries = list(p.outputs.just_heads())
    for x in queries:
        (q + Program(data)).solve().user_query(x).assert_equal((p + Program(data)).solve().user_query(x))

    check_derivations(src, views, data, queries, T)

    measure = make_smt_measure(p)
    assert measure(q).is_safe()


def check_derivations(src, views, data, queries, T=6):
    "The two maps are inverse to each other, and preserve heads and values."
    p = Program(src)
    p = Program(list(p) + list(Program(data)), inputs='', outputs=p.outputs)
    q = p.change_items(views)
    n = 0
    for x in queries:
        old = derivations(p, x, T)
        new = [p.Transform(d, q) for d in old]
        assert len(set(new)) == len(set(old))
        for d, e in zip(old, new):
            n += 1
            assert e.p is q and e.head == d.head
            assert sorted(leaves(e)) == sorted(leaves(d))
            assert q.Transform(e, p) == d
        for e in derivations(q, x, T):
            d = q.Transform(e, p)
            assert d.p is p and d.head == e.head
            assert p.Transform(d, q) == e
    assert n > 0


def leaves(d):
    if isinstance(d, (tuple, Product)) and not isinstance(d, Derivation):
        return [x for y in d for x in leaves(y)]
    return [str(d)] if Derivation.base(d) else leaves(d.body)


def test_constructor():
    # every fact of `f` has a pair in it
    check("""
    f(p(X,Z),Y) += e(X,Y) * f(p(Z,X),Y).
    f(p(X,b),Y) += c(X,Y).
    goal += f(P,Y) * w(Y).
    inputs: e(_,_); c(_,_); w(_).
    outputs: goal.
    """, 'f(p(X,Z),Y) += g(X,Z,Y).', """
    e(a,1) += 0.5. e(b,1) += 0.25. c(a,1) += 3. c(b,1) += 7. w(1) += 11.
    """, """
    g(X,Z,Y) += e(X,Y) * g(Z,X,Y).
    g(X,b,Y) += c(X,Y).
    goal += g(X,Z,Y) * w(Y).
    """, up='f')


def test_constant_in_every_call():
    # `f` has other facts too, but nobody asks for them
    check("""
    f(X,Y) += e(X,Z) * f(Z,Y).
    f(X,Y) += c(X,Y).
    goal(X) += f(X,0).
    inputs: e(_,_); c(_,_).
    outputs: goal(_).
    """, 'f(X,0) += g(X).', """
    e(1,2) += 0.5. e(2,1) += 0.25. c(1,0) += 3. c(2,0) += 5. c(1,1) += 7.
    """, """
    g(X) += e(X,Z) * g(Z).
    g(X) += c(X,0).
    goal(X) += g(X).
    """, down='f')


def test_split():
    check("""
    f(S,X) += e(X,Z) * f(S,Z).
    f(a,X) += c(X).
    f(b,X) += c(X) * c(X).
    goal += f(S,0) * f(b,1).
    inputs: e(_,_); c(_).
    outputs: goal.
    """, 'f(a,X) += fa(X). f(b,X) += fb(X).', """
    e(0,1) += 0.5. e(1,0) += 0.25. c(0) += 3. c(1) += 5.
    """, """
    fa(X) += e(X,Z) * fa(Z).
    fb(X) += e(X,Z) * fb(Z).
    fa(X) += c(X).
    fb(X) += c(X) * c(X).
    goal += fa(0) * fb(1).
    goal += fb(0) * fb(1).
    """, up='f')


def test_join():
    check("""
    f(X) += e(X,Z) * g(Z).
    g(X) += e(X,Z) * f(Z).
    f(X) += c(X).
    goal += f(0) * g(1).
    inputs: e(_,_); c(_).
    outputs: goal.
    """, 'f(X) += h(f,X). g(X) += h(g,X).', """
    e(0,1) += 0.5. e(1,0) += 0.25. c(0) += 3. c(1) += 5.
    """, """
    h(f,X) += e(X,Z) * h(g,Z).
    h(g,X) += e(X,Z) * h(f,Z).
    h(f,X) += c(X).
    goal += h(f,0) * h(g,1).
    """, up='fg')


def test_drop_equal_arguments():
    check("""
    f(A,B,Y) += e(Y,Z) * f(A,B,Z).
    f(X,X,Y) += c(Y).
    goal += f(P,Q,Y) * w(P) * v(Q).
    inputs: e(_,_); c(_); w(_); v(_).
    outputs: goal.
    """, 'f(X,X,Y) += g(Y).', """
    e(0,1) += 0.5. e(1,0) += 0.25. c(0) += 3. c(1) += 5. w(0) += 2. w(1) += 7. v(1) += 11.
    """, """
    g(Y) += e(Y,Z) * g(Z).
    g(Y) += c(Y).
    goal += g(Y) * w(P) * v(P).
    """, up='f')


def test_dropped_variable_keeps_its_multiplicity():
    p = Program("""
    f(X,Y) += c(Y).
    goal += f(X,Y).
    inputs: c(_).
    outputs: goal.
    """)
    q = p.change_items('f(X,Y) += g(Y).')
    [r] = [r for r in q if r.head.fn == 'goal']
    assert float('inf') in r.body
    for x in (p, q):
        [r] = (x + Program('c(1) += 2.')).solver2().user_query('goal')
        assert r.body == (float('inf'),)


def test_old_items_can_be_asked_for():
    # `f` is an output
    check("""
    f(a,X) += c(X).
    f(a,X) += e(X,Z) * f(a,Z).
    inputs: e(_,_); c(_).
    outputs: f(_,_).
    """, 'f(a,X) += g(X).', 'e(0,1) += 0.5. c(1) += 3.', """
    f(a,X) += g(X).
    g(X) += c(X).
    g(X) += e(X,Z) * g(Z).
    """, up='f')


def test_both_directions_at_once():
    # `k` hands a constant down to `f`, whose facts show a constructor
    check("""
    k(M,X) += f(p(X),Y) * c(Y) * d(M).
    f(P,Y) += h(P,Y).
    h(p(X),Y) += e(X,Y).
    goal += k(1,X).
    inputs: e(_,_); c(_); d(_).
    outputs: goal.
    """, 'f(p(X),Y) += f1(X,Y). h(p(X),Y) += h1(X,Y). k(1,X) += k1(X).', """
    e(0,0) += 2. e(1,0) += 3. c(0) += 5. d(1) += 7. d(2) += 11.
    """, """
    k1(X) += f1(X,Y) * c(Y) * d(1).
    f1(X,Y) += h1(X,Y).
    h1(X,Y) += e(X,Y).
    goal += k1(X).
    """, up='fh', down='k')


def test_fold_and_unfold_afterwards():
    p = Program("""
    f(a,X) += e(X,Z) * f(a,Z).
    f(a,X) += c(X).
    goal += f(a,X) * w(X).
    inputs: e(_,_); c(_); w(_).
    outputs: goal.
    """)
    data = Program('e(0,1) += 0.5. e(1,0) += 0.25. c(0) += 3. w(1) += 5.')
    q = p.change_items('f(a,X) += g(X).')
    i = next(i for i, r in enumerate(q) if r.head.fn == 'goal')
    u = q.unfold(i, 0)
    assert make_smt_measure(p)(u).is_safe()
    (u + data).solve().user_query('goal').assert_equal((p + data).solve().user_query('goal'))


@pytest.mark.parametrize('views, why', [
    ('f(X,0) += g(X).', 'no view covers'),                            # the output uses other facts
    ('f(X,Y) += g(Y).', 'drops an argument that matters'),
    ('f(X,X) += g(X).', 'no view covers'),
    ('f(X,Y) += g(X,Y). f(0,Y) += h(Y).', 'overlap'),                  # an item would have two names
    ('f(X,Y) += g(X,Y). k(X,Y) += g(X,Y).', 'overlap'),                # two items would become one
    ('f(X,Y) += k(X,Y).', 'in use'),
    ('f(X,Y) += c(X,Y).', 'in use'),
    ('c(X,Y) += g(X,Y).', 'an input'),
    ('f(X,Y) += g(X,Y,Z).', 'not determined'),
    ('f(X,Y) += 2.', 'a view has the form'),
    ('f(X,Y) += g(X) * h(Y).', 'a view has the form'),
])
def test_refuses(views, why):
    p = Program("""
    f(X,Y) += c(X,Y).
    k(X,Y) += c(Y,X).
    goal += f(X,Y) * k(X,Y).
    inputs: c(_,_).
    outputs: goal.
    """)
    with pytest.raises(ValueError, match=why):
        p.change_items(views)


def test_refuses_to_lose_facts_without_outputs():
    p = Program("""
    f(X,Y) += c(X,Y).
    goal += f(X,0).
    """)
    with pytest.raises(ValueError, match='no outputs'):
        p.change_items('f(X,0) += g(X).')


VIEWS = [
    'f(X,Y) += g(Y,X).',
    'f(a,Y) += g(Y).',
    'f(X,b) += g(X).',
    'f(a,Y) += g(Y). f(b,Y) += h(Y).',
    'f(X,a) += g(X). f(X,b) += g2(X).',
    'f(X,X) += g(X).',
    'f(X,X) += g.',
    'f(X,Y) += g(Y).',
    'f(X,Y) += g(X).',
    'f(X,Y) += g.',
    'f(X,Y) += g(1,X,Y). k(X) += g(2,X,X).',
    'k(X) += g(X,X). f(X,Y) += g3(X,Y).',
    'k(a) += g.',
    'k(X) += g.',
    'f(a,b) += g. f(b,Y) += h(Y).',
    'f(a,Y) += g(Y). k(a) += h.',
    'f(X,X) += g(X). k(a) += h.',
]


def random_program(rng):
    "Relations f/2 and k/1 over the constants a and b, without cycles that fail to converge."
    def arg():
        return rng.choice(['X', 'Y', 'Z', 'X', 'Y', 'a', 'b'])

    def call(names='fkcde'):
        f = rng.choice(names)
        return f'{f}({arg()},{arg()})' if f in 'fc' else f'{f}({arg()})'
    rules = [f'{call("f")} += {call("cde")} * {call("cde")}.', f'{call("k")} += {call("cde")}.']
    for _ in range(rng.randint(1, 3)):
        body = [call() for _ in range(rng.randint(1, 2))]
        rules.append(f'{call("fk")} += {" * ".join(body)} * 0.1.')
    goal = rng.choice(['goal', 'goal(X)'])
    for _ in range(rng.randint(1, 2)):
        rules.append(f'{goal} += {call("fk")} * {call("fkcde")}.')
    out = 'goal' if goal == 'goal' else 'goal(_)'
    if rng.random() < .2: out += '; k(_)'
    return '\n'.join(rules) + f'\ninputs: c(_,_); d(_); e(_).\noutputs: {out}.'


def random_data(rng):
    facts = [f'c({x},{y})' for x in 'ab' for y in 'ab'] + [f'{f}({x})' for f in 'de' for x in 'ab']
    return '\n'.join(f'{x} += {rng.randint(1, 9) / 10}.' for x in facts if rng.random() < .8)


def random_case(seed):
    "None: refused, or no answer to compare.  Otherwise the kind of view that was accepted."
    from arsenal.robust import Timeout, timelimit
    rng = random.Random(seed)
    src, views, data = random_program(rng), rng.choice(VIEWS), Program(random_data(rng))
    p = Program(src)
    try:
        q = p.change_items(views)
    except ValueError:
        return
    assert make_smt_measure(p)(q).is_safe()
    try:
        with timelimit(10):
            charts = [(x + data).solver2() for x in (p, q)]
            for c in charts: c.forward_chaining() if hasattr(c, 'forward_chaining') else c()
            for x in p.outputs.just_heads():
                a, b = [c.user_query(x) for c in charts]
                b.assert_equal(a)
    except Timeout:
        return
    return views


def test_random():
    accepted = {random_case(seed) for seed in range(300)} - {None}
    assert len(accepted) >= 10
