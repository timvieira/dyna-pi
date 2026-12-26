from dyna import Program
from dyna.transform.generate import definitions
from .test_hoist import SPLIT_HEAD, STACK, STACK_DATA, check


def results(p, kind):
    return [q for key, job in definitions(p) if key[0] == kind for q in [job()] if q is not None]


def test_climb_up_leaves_out_carried_variables():
    # P is in two subgoals, so slashing out a single subgoal does not help
    p = Program("""
    v(P,Y) += d(P) * f(P) * c(Y).
    v(P,Y) += v(P,Z) * r(Z,Y).
    inputs: d(_); f(_); c(_); r(_,_).
    outputs: v(_,_).
    """)
    qs = results(p, 'up')
    assert min(q.degree for q in qs) == 2
    data = "d(0) += 2. d(1) += 3. f(0) += 5. c(0) += 7. r(0,1) += 11. r(1,2) += 13."
    for q in qs:
        have = q.spawn(list(q.rules))(data, solver=2).sol().user_query('v(0,Y)')
        want = p.spawn(list(p.rules))(data, solver=2).sol().user_query('v(0,Y)')
        have.assert_equal(want)


def test_climb_down_transposes():
    p = Program("""
    path(I,I) += 1.
    path(I,K) += path(I,J) * edge(J,K).
    goal(I) += path(I,K) * stop(K).
    inputs: edge(_,_); stop(_).
    outputs: goal(_).
    """)
    qs = results(p, 'down')
    assert qs and min(q.degree for q in qs) == 2
    data = "edge(0,1) += 2. edge(1,2) += 3. edge(0,2) += 5. stop(1) += 7. stop(2) += 11."
    for q in qs:
        have = q.spawn(list(q.rules))(data, solver=2).sol().user_query('goal(I)')
        want = p.spawn(list(p.rules))(data, solver=2).sol().user_query('goal(I)')
        have.assert_equal(want)


def test_values_with_a_stack():
    p = Program(STACK)
    for kind in ('up', 'down'):
        for q in results(p, kind): check(q, STACK_DATA, 47)


def test_split_head():
    g = Program(SPLIT_HEAD).optimizer(HOIST=('define',), hoist_share=0.5)
    for _ in g.run_agenda(5000):
        if g._best.prune().degree <= 3: break
    assert g._best.prune().degree == 3


if __name__ == '__main__':
    from arsenal import testing_framework
    testing_framework(globals())
