from dyna import Program
from dyna.transform.hoist import hoist, hoist_proposals, is_range_restricted

SPLIT_HEAD = """
r(I,I,K) += word(I,K).
r(P,I,K) += r(P,I,J) * ra(P,C) * l(C,J,K).
l(P,I,K) += r(P,I,K).
l(P,I,K) += l(C,I,J) * la(C,P) * l(P,J,K).
goal += l(P,0,N) * len(N).
inputs: word(_,_); ra(_,_); la(_,_); len(_).
outputs: goal.
"""

STACK = """
pda([],0) += 1.
pda([X|Rest],K) += pda(Rest,J) * shift(X,J,K).
pda([X|Rest],K) += pda([Z,Y|Rest],K) * reduce(X,Y,Z).
goal += pda([s],N) * len(N).
inputs: shift(_,_,_); reduce(_,_,_); len(_).
outputs: goal.
"""

STACK_DATA = """
shift(a,0,1) += 2.
shift(b,1,2) += 3.
shift(s,0,2) += 5.
reduce(s,a,b) += 7.
len(2) += 1.
"""


def check(p, data, want):
    p.spawn(list(p.rules))(data, solver=2).sol().user_query('goal').assert_equal(f'goal += {want}.')


def test_proposals_are_few_and_include_the_split_head_speedup():
    p = Program(SPLIT_HEAD)
    proposals = [positions for _, positions in hoist_proposals(p)]
    assert {2: 0, 3: 2} in proposals
    assert len(proposals) < 20            # there are over 1000 choices of parameters


def test_hoist_split_head():
    p = Program(SPLIT_HEAD)
    [(x, positions)] = [(x, pos) for x, pos in hoist_proposals(p) if pos == {2: 0, 3: 2}]
    q = hoist(p, x, positions)
    assert p.degree == 5 and q.degree == 4
    assert is_range_restricted(q)


def test_search_finishes_split_head():
    # Fold and unfold alone stop at degree 4.  (Start from the hoisted program, so that the test does not depend on
    # how the search divides its time.)
    p = Program(SPLIT_HEAD)
    [(x, positions)] = [(x, pos) for x, pos in hoist_proposals(p) if pos == {2: 0, 3: 2}]
    g = hoist(p, x, positions).optimizer()
    for _ in g.run_agenda(5000):
        if g._best.degree <= 3: break
    assert g._best.degree == 3


def test_search_tries_hoists():
    p = Program("""
    value(P,Y) += contributed(Y) * deposit(P).
    value(P,Y) += value(P,Z) * rate(Z,Y).
    inputs: deposit(_); rate(_,_); contributed(_).
    outputs: value(_,_).
    """)
    assert p.degree == 3
    g = p.optimizer(HOIST=('slash', 'lct')).run(1000)      # the agenda runs dry, and then only hoisting is left
    assert g._best.prune().degree == 2


def test_search_ends_when_a_hoist_never_does():
    p = Program("""
    goal += f(X) * g(X).
    inputs: f(_); g(_).
    outputs: goal.
    """)

    def endless():
        while True: pass

    s = p.optimizer(HOIST=('slash',), hoist_limit=0.3)
    s._hoists.append((1, iter([endless]), 0.1))
    assert list(s.run_agenda(1000))         # used to retry forever
    assert not s._hoists
    assert s.hoist_stats['timeout'] == 3    # 0.1, 0.2 and 0.3 seconds
    assert s.hoist_stats['dropped'] == 1


def test_slash_other_items_with_shared_variables():
    # Regression: the head pda([X|Rest],K) and the subgoal pda(Rest,J) of one rule share `Rest`.  Without renaming
    # them apart they do not unify, and Slash and LCT lost the derivations that pass through $other(pda(...)).
    p = Program(STACK)
    check(p, STACK_DATA, 47)
    q = p.slash('reduce(X,Y,Z)', {1: 0, 2: 1})
    check(q, STACK_DATA, 47)


def test_lct_driver_runs():
    # Regression: the driver passed the divisor where LCT expects the positions
    Program("""
    x += b.
    x += a * x.
    inputs: a; b.
    outputs: x.
    """).optimizer(ALLOW_LCT=True).run(20)


def test_prune_fast_after_abbreviate():
    # Regression: `abbreviate` can declare the builtin `$bound` as an input
    q = Program(SPLIT_HEAD).slash("r(P,I,J)", {2: 0, 3: 2}).elim(0).prune().abbreviate()
    q.prune_fast()


def test_measure_of_unfolded_builtin():
    # Regression: a builtin has no defining rule, so the unfold has no clause measure to look up
    p = Program(STACK).normalize_unification2()
    p.optimizer().run(100)


if __name__ == '__main__':
    from arsenal import testing_framework
    testing_framework(globals())
