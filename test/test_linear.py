import pytest
from semirings import Boolean, MaxTimes, MaxPlus
from dyna import Program, SolverLimitation


def test_basics():

    if 0:
        # [2022-11-26 Sat] The following program is not "linear" under a strict
        # definition of each rule has ≤ 1 item in its body.  That said, there is
        # an evaluation order which "eliminates" the subgoals `a` and `b` and
        # then we are only left with the linear cyclic program over `x`.
        p = Program("""
        x += b.
        x += a * x.

        a += 0.5.
        b += 1.

        """)

    p = Program("""
    x += 1.
    x += 0.5 * x.
    """)

    p.solve_linear().assert_equal(p.sol())


def test_nonground_geom():
    # Non-ground geometric series
    p = Program("""
    x(I) += 1.
    x(I) += 0.5 * x(I).
    """)

    p.solve_linear().assert_equal(p.sol())


def test_nonground2():
    p = Program("""
    g(X) += f(X,4).

    f(X,Y) += 2.
    f(X,4) += 3.
    f(3,4) += 5.
    f(3,Y) += 7.

    """)

    p.solve_linear().assert_equal(p.sol())


def test_infinite_multiplicity():
    p = Program("""
    goal += 2 * f(X).
    f(X) += 3.
    """)

    p.solve_linear().assert_equal(p.sol())


INF = float('inf')

# In all of these, a subgoal matches an item that is more general, or several items.
NONGROUND = [
    ('goal += f(1).  f(X) += 3.', 3),
    ('goal += f(1).  f(X) += 3.  f(1) += 4.  f(2) += 5.', 7),
    ('goal += f(X,X).  f(1,Y) += 3.  f(X,2) += 4.', 7),
    ('goal += f(X).  f(X) += 3.', INF),
    ('goal += g(1).  g(X) += 0.5 * g(X).  g(X) += f(X,2).  f(X,Y) += 3.  f(1,Y) += 4.', 14),
    # constants and built-ins are coefficients
    ('goal += 2 * f(X) * (X = 1).  f(X) += 3.', 6),
    ('goal += f(X) * (X < 2).  f(1) += 3.  f(2) += 4.', 3),
    ('goal += 0 * f(X).  goal += 1.  f(X) += 3.', 1),
    ('goal += 3 * (X = Y).', INF),
    ('goal += 0.00000001 * f.  f += 100000000.', 1),                               # a small coefficient counts
]


def value(chart):
    [r] = chart.user_query('goal')
    [v] = r.body
    return v


@pytest.mark.parametrize('src, want', NONGROUND)
def test_items_with_variables(src, want):
    p = Program(src, inputs='', outputs='goal.')
    for chart in (p.solve_linear(), p.newton(), p.solver2()('')): assert value(chart) == pytest.approx(want)


@pytest.mark.parametrize('src, want', [
    ('goal += f(1) * f(2).  f(X) += 3.  f(1) += 4.', 21),
    ('goal += f(X) * w(X).  f(X) += w(X) * w(1).  f(X) += 1.  w(1) += 2.  w(2) += 3.', 2*(2*2 + 1) + 3*(3*2 + 1)),
    ('goal += f(X) * g(X) * (X < 2).  f(X) += 3.  g(1) += 4.  g(2) += 5.', 12),
    ('goal += f * g.  f += h(X).  h(X) += 1.  g += 0 * f.  goal += 1.', 1),
    ('goal += t(1).  t(X) += 0.1.  t(X) += t(X) * t(1).', (1 - (1 - 0.4)**0.5) / 2),
])
def test_newton_on_items_with_variables(src, want):
    p = Program(src, inputs='', outputs='goal.')
    assert value(p.newton()) == pytest.approx(value(p.solver2()(''))) == pytest.approx(want)


def test_a_builtin_can_wait_for_a_later_one():
    p = Program('goal += f(X) * (Y > 1) * (Y = X).  f(1) += 3.  f(2) += 4.', inputs='', outputs='goal.')
    assert value(p.solve_linear()) == value(p.newton()) == 4


def test_what_it_cannot_solve():
    with pytest.raises(SolverLimitation): Program('goal += f * f.  f += 1.').solve_linear()
    with pytest.raises(SolverLimitation): Program('goal += f(X) * (X < 2).  f(X) += 1.').solve_linear()


@pytest.mark.parametrize('semiring', [Boolean, MaxTimes, MaxPlus])
def test_a_value_in_front_of_a_body(semiring):
    "Some semirings try to multiply a value with the rest of the body."
    p = Program('goal += f(X) * (X = 1) * f(X).  f(X).', inputs='', outputs='goal.', semiring=semiring)
    for q in (p, p.run_builtins(), p.snap_unifications()):
        assert all(value(chart) == semiring.one for chart in (q.agenda(), q.seminaive(), q.newton(), q.solver2()('')))
    assert value(p.abbreviate().abbreviate().solver2()('')) == semiring.one


if __name__ == '__main__':
    from arsenal import testing_framework
    testing_framework(globals())
