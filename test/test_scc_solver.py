import numpy as np
import pytest

from arsenal.robust import Timeout, timelimit

from dyna import Program, term
from dyna.execute.solver2 import Solver as Solver2


# Most programs in this file converge under both bounding strategies —
# magic prunes more aggressively but the bare Boolean SCC pass also
# terminates. Parametrizing over both checks the unified `scc_solver`
# path against each.
@pytest.fixture(params=[False, True], ids=['no-magic', 'magic'])
def magic(request):
    return request.param


def test_geoms(magic):

    p = Program("""
    a += 1.
    a += a * 0.5.
    """, '', 'a.')

    p.scc_solver(magic=magic).user_query('a').assert_equal("""
    a += 2.
    """, precision=3)

    p = Program("""
    a(X) += 1.
    a(X) += a(X) * 0.5.
    """, '', 'a(_).')

    d = p.scc_solver(solver=2, magic=magic)
    d.user_query('a(X)').assert_equal("""
    a(X) += 2.
    """, precision=3)

    d.user_query('a("meow")').assert_equal("""
    a("meow") += 2.
    """, precision=3)


def test_nonground_basics(magic):

    p = Program("""
    f(X,Y) += 1.
    f(3,Y) += 2.
    f(X,4) += 3.
    f(3,4) += 4.

    g(3).
    g(4).
    h(3).
    h(4).
    h(5).

    goal += g(I) * f(I,J) * h(J).
    """, '', 'goal.')

    d = p.scc_solver(solver=2, magic=magic)

    def f(X, Y):
        f = 1
        if X == 3: f += 2
        if Y == 4: f += 3
        if X == 3 and Y == 4: f += 4
        return f

    goal = sum(f(I, J) for I in (3, 4) for J in (3, 4, 5))

    d.user_query('goal').assert_equal(f"""
    goal += {goal}.
    """)


def test_nonlinear(magic):
    # Nonlinear body (`a(I,J) * a(J,K)`) exercises `linearize()`. This
    # was a regression: `scc_solver(solver=2)` used to double-linearize,
    # giving `$gen*` names that didn't match between passes, so the
    # priority filter pruned every `b(_,_)` update. Now both passes
    # share one linearization.

    p = Program("""
    g(3).
    g(4).

    goal += g(I) * g(I).

    a(0,0) += 1.
    a(0,1) += 2.
    a(1,0) += 3.
    a(1,1) += 4.

    b(I,K) += a(I,J) * a(J,K).
    """, '', 'goal. b(_,_).')

    d = p.scc_solver(solver=2, magic=magic)

    d.user_query('goal').assert_equal("""
    goal += 2.
    """)

    a = np.array([[1, 2], [3, 4]])
    aa = a @ a
    d.user_query('b(I,K)').assert_equal(f"""
    b(0, 0) += {aa[0, 0]}.
    b(0, 1) += {aa[0, 1]}.
    b(1, 0) += {aa[1, 0]}.
    b(1, 1) += {aa[1, 1]}.
    """)


def test_infinite_diagonal(magic):
    # In Boolean, only the diagonal `g(X,X)` is true, so even bare
    # bounding terminates on `goal(X,X)`. Both passes should agree.
    p = Program("""
    goal(X1,X4) += g(X1,X2) * g(X2,X3) * g(X3,X4).
    g(X,X) += 2.
    """, '', 'goal(_,_).')

    p.scc_solver(solver=2, magic=magic).user_query('goal(X,X)').assert_equal("""
    goal(X, X) += 8.
    """)


def test_builtins(magic):

    p = Program("""
    f(0).
    f(Y) += f(X), Y is X+1, X < 5.
    """, '', 'f(_).')

    p.scc_solver(solver=2, magic=magic).user_query('f(_)').assert_equal("""
    f(0) += 1.
    f(1) += 1.
    f(2) += 1.
    f(3) += 1.
    f(4) += 1.
    f(5) += 1.
    """)


def test_small_cky(magic):
    # Ambiguous grammar — `goal` equals the number of parse trees, so
    # the assertion catches both under- and over-derivation.

    p = Program("""
    phrase(X,I,K) += rewrite(X,Y,Z) * phrase(Y,I,J) * phrase(Z,J,K).
    phrase(X,I,K) += rewrite(X,Y) * word(Y,I,K).
    goal += phrase("ROOT", 0, N) * length(N).

    word("a", 0, 1) += 1.
    word("b", 1, 2) += 1.
    length(2) += 1.

    rewrite("ROOT", "A", "B") += 1.
    rewrite("ROOT", "C", "D") += 1.
    rewrite("A", "a") += 1.
    rewrite("B", "b") += 1.
    rewrite("C", "a") += 1.
    rewrite("D", "b") += 1.
    """, '', 'goal.')

    p.scc_solver(solver=2, magic=magic).user_query('goal').assert_equal("""
    goal += 2.
    """)


def test_data_arg(magic):
    # `data` is added to the program for both passes; supports a string
    # or a Program.
    p = Program("""
    goal += f(X).
    """, 'f(X).', 'goal.')

    d = p.scc_solver(solver=2, magic=magic, data="""
    f(1) += 2.
    f(2) += 3.
    """)
    d.user_query('goal').assert_equal("""
    goal += 5.
    """)

    d2 = p.scc_solver(solver=2, magic=magic, data=Program("""
    f(1) += 2.
    f(2) += 3.
    """))
    d2.user_query('goal').assert_equal("""
    goal += 5.
    """)


def test_input_with_rules(magic):
    # was a regression: an input that also has rules was treated as a leaf, so
    # pass 1 never reached `x(1)`, and pass 2 silently discarded its update.
    p = Program("""
    x(1) += c(1).
    y(1) += x(1) * 0.5.
    goal += y(1).
    inputs: y(_); c(_).
    outputs: goal.
    """)

    p.scc_solver(magic=magic, data='c(1) += 1. y(1) += 1.').user_query('goal').assert_equal("""
    goal += 1.5.
    """)

    # no data for `y`: only its rules contribute
    p.scc_solver(magic=magic, data='c(1) += 1.').user_query('goal').assert_equal("""
    goal += 0.5.
    """)


def test_input_with_rules_partial_declaration(magic):
    # The declaration covers part of `f` and the rule defines another part.
    p = Program("""
    f(1,X) += g(X).
    goal += f(I,X).
    inputs: f(0,_); g(_).
    outputs: goal.
    """)

    p.scc_solver(magic=magic, data='f(0,5) += 1. g(7) += 1.').user_query('goal').assert_equal("""
    goal += 2.
    """)


def test_recursive_input_is_output(magic):
    # `p` is an input, an output, and recursive.
    p = Program("""
    p(J) += p(I) * e(I,J).
    inputs: p(_); e(_,_).
    outputs: p(_).
    """)

    p.scc_solver(magic=magic, data="""
    p(1) += 1. p(2) += 1.
    e(1,2) += 0.5. e(2,3) += 1.
    """).user_query('p(_)').assert_equal("""
    p(1) += 1.
    p(2) += 1.5.
    p(3) += 1.5.
    """)


def test_lookup_input_with_rules():
    # `lookup` leaves an input as itself, even if it also has rules.  The item
    # denotes its full value, so adding its rules would double count them.
    p = Program("""
    y(1) += x(1) * 0.5.
    goal += y(1).
    inputs: y(_); x(_).
    outputs: goal.
    """)
    p.user_lookup('y(1)').assert_equal('y(1) += y(1).')


# ----------------------------------------------------------------------
# Stress tests: programs where magic-bounding is *necessary* for
# pass-1 termination. These are deliberately not parametrized — the
# `magic=False` variant would diverge.
# ----------------------------------------------------------------------

def test_ground_term_growth_needs_magic():
    # Bare Boolean pass diverges (each iteration mints `f(g^n(0))` for
    # n=0,1,2,...). Magic templates seed `$magic(goal)`, which demands
    # only the specific instance `f(g(g(g(0))))` and propagates that
    # specific demand down the recursion — finite chart.

    p = Program("""
    f(0).
    f(g(X)) += f(X).
    goal += f(g(g(g(0)))).
    """, '', 'goal.')

    d = p.scc_solver(solver=2, magic=True)
    assert not d.pass1_interrupted, 'magic should bound pass-1 to fixpoint'
    d.user_query('goal').assert_equal("""
    goal += 1.
    """)


@pytest.mark.timelimit
def test_ground_term_growth_bare_diverges():
    # Like `test_ground_term_growth_needs_magic`, without magic: the bare
    # bounding pass diverges — pass-1 must be budget-truncated.  It counts with
    # numbers, because terms that get deeper can reach Python's recursion limit
    # before the budget runs out.
    p = Program("""
    f(0).
    f(Y) += f(X), Y is X+1.
    goal += f(3).
    """, '', 'goal.')

    d_bare = p.scc_solver(solver=2, magic=False, budget=.2)
    assert d_bare.pass1_interrupted, 'bare Boolean pass should diverge'


def test_path_query_finite_with_magic():
    # Transitive closure on a small chain, queried for a specific source
    # node. Without magic, `path(X, Y)` is computed for all reachable
    # pairs. With magic seeded from `goal`, demand propagates
    # `path("a", _)` and the chart stays focused.

    p = Program("""
    edge("a", "b") += 1.
    edge("b", "c") += 1.
    edge("c", "d") += 1.

    path(X, Y) += edge(X, Y).
    path(X, Y) += edge(X, Z) * path(Z, Y).

    goal += path("a", "d").
    """, '', 'goal.')

    d = p.scc_solver(solver=2, magic=True)
    d.user_query('goal').assert_equal("""
    goal += 1.
    """)


def test_bodied_output_seed_unification():
    # A bodied output `goal(X) :- X = 5` should restrict the magic seed
    # to that single binding, so only `goal(5)` enters the chart even
    # though `goal(3)` and `goal(7)` are ground facts in the program.

    outputs = Program('goal(X) :- X = 5.')
    p = Program("""
    goal(3) += 1.
    goal(5) += 1.
    goal(7) += 1.
    """, '', outputs)

    d = p.scc_solver(solver=2, magic=True)
    d.user_query('goal(_)').assert_equal("""
    goal(5) += 1.
    """)


def test_bodied_output_seed_derived_binder(magic):
    # was a regression: the output's body was never demanded, so the seed waited
    # for `want`, and `want` waited for its demand.
    p = Program("""
    goal(1) += 1.
    goal(2) += 1.
    goal(3) += 1.
    want(X) += also(X).
    also(X) += c(X).
    """, 'c(_).', Program('goal(X) :- want(X).'))

    p.scc_solver(magic=magic, data='c(1) += 1. c(3) += 1.').user_query('goal(_)').assert_equal("""
    goal(1) += 1.
    goal(3) += 1.
    """)


def test_bodied_output_seed_input_with_rules(magic):
    # `want` is an input that also has a rule; both sources are demanded.
    p = Program("""
    goal(1) += 1.
    goal(2) += 1.
    goal(3) += 1.
    want(2) += 1.
    """, 'want(_).', Program('goal(X) :- want(X).'))

    p.scc_solver(magic=magic, data='want(1) += 1.').user_query('goal(_)').assert_equal("""
    goal(1) += 1.
    goal(2) += 1.
    """)


def test_bodied_output_seed_chained_binders(magic):
    # The second subgoal's demand is bound by the first.
    p = Program("""
    goal(1) += 1.
    goal(2) += 1.
    goal(3) += 1.
    want(X) += c(X).
    ok(X) += e(X).
    """, 'c(_). e(_).', Program('goal(X) :- want(X), ok(X).'))

    p.scc_solver(magic=magic, data="""
    c(1) += 1. c(2) += 1. e(2) += 1. e(3) += 1.
    """).user_query('goal(_)').assert_equal("""
    goal(2) += 1.
    """)


def test_bodied_output_seed_input_binder():
    # Bodied output `goal(X) :- want(X)` with `want` declared as input —
    # the seed body is range-restricted by the input data, so only the
    # demanded `goal(_)` items are computed. This is the canonical use
    # case: client-specified queries (`want`) filter what gets derived.

    outputs = Program('goal(X) :- want(X).')
    p = Program("""
    goal(0) += 1.
    goal(1) += 1.
    goal(2) += 1.
    goal(3) += 1.
    goal(4) += 1.
    inputs: want(_).
    """, '', outputs)

    d = p.scc_solver(solver=2, magic=True, data='want(1) += 1. want(3) += 1.')
    d.user_query('goal(_)').assert_equal("""
    goal(1) += 1.
    goal(3) += 1.
    """)


def test_bodied_output_finite_range():
    # Bodied output `goal(X) :- myrange(X)` with `myrange` declared
    # input restricts demand to the finite client-supplied range.
    # Items in `h` outside that range (15, 20) are never demanded and
    # so never enter the chart.

    outputs = Program('goal(X) :- myrange(X).')
    p = Program("""
    h(0) += 1.
    h(5) += 1.
    h(10) += 1.
    h(15) += 1.
    h(20) += 1.
    goal(X) += h(X).   % Note: h(X) is intentionally dead

    """, 'myrange(X).', outputs)

    d = p.scc_solver(solver=2, magic=True,
                     data='myrange(0) += 1. myrange(5) += 1. myrange(10) += 1.')
    d.user_query('goal(_)').assert_equal("""
    goal(0) += 1.
    goal(5) += 1.
    goal(10) += 1.
    """)
    # h(15), h(20) should NOT be in the chart — their demand was pruned.
    d.user_query('h(_)').assert_equal("""
    h(0) += 1.
    h(5) += 1.
    h(10) += 1.
    """)


def test_bodied_output_seed_structurally_preserved():
    # Structural check: the body of an output declaration appears
    # verbatim in the magic seed rule (modulo SIPS reordering).

    outputs = Program('goal(X) :- want(X).')
    p = Program("goal(X) += 1.", 'want(_).', outputs)
    mt = p.magic_templates()

    [seed] = [r for r in mt.rules
              if isinstance(r.head, type(p.outputs.rules[0].head))
              and r.head.fn == mt.magic_fn
              and r.head.args[0].fn == 'goal']
    assert any(b.fn == 'want' for b in seed.body), \
        f'output body atom should appear in magic seed; got {list(seed.body)}'


@pytest.mark.parametrize('pred', ['f', 'score'])
def test_magic_termination_name_independent(pred):
    # Regression: magic-set demand termination must not depend on the
    # recursive predicate's *spelling*. This list-fold with an undeclared
    # `input`/`w` once diverged for some names (e.g. `f`) and terminated for
    # others (e.g. `score`) because the SIPS body ordering tied on every
    # criterion except the canonical `str(a)` tiebreak, which sorts on the
    # predicate name. Dep-graph leaves (predicates that demand nothing, here the
    # fact-defined `input`/`w`) are now ordered as binders, range-restricting
    # the demand for *every* name.
    rules = (f'{pred}([]) += 1. {pred}([A|S]) += w(A) * {pred}(S). '
             f'goal += {pred}(W) * input(W).')
    data = 'input([a,b]). w(a) += 2. w(b) += 3.'

    d = Program(rules + ' ' + data, '', 'goal.').scc_solver(solver=2, magic=True)
    assert not getattr(d, 'pass1_interrupted', False)
    d.user_query('goal').assert_equal("goal += 6.")


if __name__ == '__main__':
    from arsenal.testing_framework import testing_framework
    testing_framework(globals())


@pytest.mark.parametrize('magic', [False, True])
def test_open_output_and_open_chart_item(magic):
    # Canonical items share their variables.  The search for dependencies used to bind the variables of the output
    # h($X0,$X1,$X2), and so also those of h(p0,$X0,$X0) in the chart.  Items that are needed then looked useless.
    p = Program("""
    h(P,T,T) += nil(P).
    h(P,Q,R) += c(P,X,P2) * v(Q,X,Q2) * h(P2,Q2,R).
    v(P,X,Q) += c(P,X,Q).
    inputs: nil(_); c(_,_,_).
    outputs: h(_,_,_).
    """)
    data = """
    nil(p0) += 1.
    c(p1,a,p0) += 1.
    c(p2,b,p0) += 1.
    """
    s = (p + Program(data)).scc_solver(solver=2, magic=magic)
    s.sol().user_query('h(X,Y,Z)').assert_equal("""
    h(p0,T,T) += 1.
    h(p1,p1,p0) += 1.
    h(p2,p2,p0) += 1.
    """)


@pytest.mark.timelimit
def test_time_limit_of_the_caller(magic):
    # The passes stop quietly when their own budget runs out.  A limit that the
    # caller set is not theirs: they used to stop quietly for that too, and
    # returned a chart with answers missing.
    p = Program("""
    f(0).
    f(Y) += f(X), Y is X+1.
    goal += f(X).
    """, '', 'goal.')

    with pytest.raises(Timeout), timelimit(.2):
        p.scc_solver(solver=2, magic=magic)


def test_foreign_timeout_is_not_swallowed(monkeypatch):
    # Without signals, so that this also runs under coverage.
    p = Program("""
    goal += 1.
    """, '', 'goal.')

    def interrupted(self):
        raise Timeout()
    monkeypatch.setattr(Solver2, '_forward_chaining', interrupted)

    with pytest.raises(Timeout):
        p.scc_solver(solver=2)

    # within a budget it is taken for our own
    assert p.scc_solver(solver=2, budget=60).pass1_interrupted


def test_magic_does_not_ask_for_facts():
    # `e` is a table: the rules use it as it is, and there is no demand for it.
    p = Program("""
    e(0,1). e(1,2). e(5,6).
    path(X,X) += 1.
    path(X,Z) += path(X,Y) * e(Y,Z).
    goal += path(0,2).
    """, '', 'goal.')

    m = p.magic_templates()
    demanded = {r.head.args[0].fn for r in m if r.head.fn == m.magic_fn}
    assert demanded == {'goal', 'path'}
    p.scc_solver(solver=2, magic=True).user_query('goal').assert_equal('goal += 1.')


def test_magic_with_facts_and_rules_for_one_relation(magic):
    # `n` has a fact and a recursive rule, so it is demanded.  The fact stays
    # as it is.  The head n(s(X)) and the subgoal n(X) share a variable, but
    # the subgoal still matches the rule.
    p = Program("""
    n(z) += 2.
    n(s(X)) += n(X) * w(X).
    w(z) += 3.  w(s(z)) += 5.
    goal += n(s(s(z))).
    """, '', 'goal.')

    m = p.magic_templates()
    assert {r.head.args[0].fn for r in m if r.head.fn == m.magic_fn} == {'goal', 'n'}
    assert [list(r.body) for r in m.lookup(term('n(z)'))] == [[2]]
    p.scc_solver(solver=2, magic=magic).user_query('goal').assert_equal('goal += 30.')
