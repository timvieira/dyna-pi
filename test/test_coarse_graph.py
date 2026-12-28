from itertools import combinations

from dyna import Program, term, unifies
from dyna.util import Hypergraph


def assert_disjoint(xs):
    for x,y in combinations(xs, 2):
        assert not unifies(x, y), [x,y]


def test_coarsen():
    p = Program("""
    f(3,Y).
    f(X,4).

    g(X).

    h(3).
    h(4).

    p(X1,"cat").
    p(X2,"dog").

    q([X1,"cat"|Xs]).
    q([X2,"dog"|Ys]).
    q([X|Xs]).

    outputs: X.
    """)

    nodes = p._coarse_graph().nodes
    print(nodes)

    # The nodes must be disjoint!
    assert_disjoint(nodes)

    nodes.to_program().assert_equal("""
    f(X,Y).
    g(X).
    h(3).
    h(4).
    p(X1,"cat").
    p(X2,"dog").
    q([X|Xs]).
    """)


def test_coarse_overlapping_patterns():
    # Regression (the "old failure"): a predicate appearing with a doubly-structured pattern
    # (`st(_,0)` and `st(_,1)`), a diagonal (`span(A,B,A,B)`), and a pos0-structured/pos2-var rule made
    # the coarse-graph `DisjointEstimate` leave TWO overlapping `span/4` type-patterns unmerged -- so
    # `nodes.root` of a doubly-structured atom raised "did not find a unique type".  (Surfaced while
    # magic-solving a Defun+span program; root cause: set-relation comparisons must rename apart.)
    p = Program("""
    inputs: p(_). outputs: goal.
    goal += span(st(W,0),G10,st(H,1),G11) * p(W).
    span(A,B,A,B) += 1.
    span(st(S,0),Buf,G3,G4) += p(S).
    span(st(S2,1),G14,G7,G8) += p(S2).
    """)
    cg = p._coarse_graph()                                  # must not raise
    span_nodes = [x for x in cg.nodes if str(x).startswith('span')]
    assert len(span_nodes) == 1, span_nodes                # overlapping patterns collapse to one
    assert_disjoint(cg.nodes)                               # and the partition stays disjoint
    p.scc_solver(solver=2, magic=True)                     # the full magic path is reachable


def test_coarse_overlap_after_merge():
    # `q([X],Z)` overlaps with `q(X,X)` only, but merging the two gives `q(A,B)`, which overlaps with
    # `q(f(z),[Z|X])` too.  This used to raise "did not find a unique type".
    p = Program("""
    inputs: w(_). outputs: goal.
    q(X,X) += w(X).
    q(f(z),[Z|X]) += 1.
    goal += q([X],Z).
    """)
    assert_disjoint(p._coarse_graph().nodes)
    for magic in [False, True]:
        s = p.scc_solver(data='w([a]) += 3. w(a) += 5.', solver=2, magic=magic)
        s.user_query('goal').assert_equal('goal += 3.')


def test_coarse_hypergraph():
    from dyna import canonicalize

    p = Program("""
    goal += h(I,I).
    h(I,K) += f(I,J) * g(J,K).

    inputs: f(_,_); g(_,_).
    """)

    g = p.coarse_hypergraph()
    print(g)

    n = lambda x: canonicalize(term(x))

    gg = Hypergraph()
    gg.add_edge(n('f(_,_)'), None)
    gg.add_edge(n('g(_,_)'), None)
    gg.add_edge(n('goal'), 0, n('h(_,_)'))
    gg.add_edge(n('h(_,_)'), 1, n('f(_,_)'), n('g(_,_)'))

    assert gg.nodes == g.nodes
    print(gg)
    assert g == gg
