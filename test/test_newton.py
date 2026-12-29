import numpy as np

from dyna import Program, Symbol, Rule, Term
import pytest
from semirings import MinPlus, Float, NonNeg


def test_geom1():
    p = Program("""
    x += 1.
    x += 0.5 * x.

    outputs: x.

    """)

    have = p.newton()

    want = p.sol()

    have.assert_equal(want)


def test_geom_nonground():
    p = Program("""
    x(I) += 1.
    x(I) += 0.5 * x(I).

    outputs: x(I).

    """)

    have = p.newton()

    want = p.fc()

    have.assert_equal(want)


def test_geom_symbol():
    p = Program("""
    x += `b`.
    x += `a` * x.

    outputs: x.

    """, semiring=Symbol)

    have = p.newton()

    #have.assert_equal(want)
    print(have)

    a,b = map(Symbol.lift, 'ab')
    assert len(have) == 1 and have.rules[0].body[0] == a.star() * b


def test_catalan_symbol():

    # this CFG generates the language a*
    p = Program("""
    x.
    x += `a`.
    x += x * x.

    outputs: x.

    """, semiring=Symbol)

    have3 = p.newton(T=3)
    have4 = p.newton(T=4)
    #print(have)
    #print(have4)
    have3.assert_equal(have4)

    have = p.newton()
    #print(have)
    #have.assert_equal(want)

    a = Symbol.lift('a')

    assert have.rules[0].body[0] == a.star()


def test_infinite_multiplicity():
    p = Program("""

    goal += f(X).

    f(1) += 2.
    f(X) += 3.

    g(X) += f(X) * 4.

    outputs: goal.

    """).lift_semiring(MinPlus)

    have = p.newton()
    want = p.fc()
    have.assert_equal(want)


def test_catalan():

    p = Program("""
    x += .1.
    x += x * x.

    outputs: x.

    """)

    have = p.newton()

    #want = p.sol()
    want = p.fc()

    have.assert_equal(want)


def test_catalan_slow():

    p = Program("""
    x += 0.5.
    x += 0.5 * x * x.

    outputs: x.

    """)

    have = p.newton(verbosity=2, fmt=lambda x: x.__repr__(numbered=0))

    #want = p.sol()
    #want = p.fc()

    have.assert_equal('x += 1.', precision=3)



def test_catalan_nonground():

    p = Program("""
    x(I) += .1.
    x(I) += x(I) * x(I).

    outputs: x(I).

    """)

    have = p.newton()

    want = p.fc()

    have.assert_equal(want)


def test_simple():
    p = Program("""
    x += .21.
    x += x * y * z.
    y += 1 * x.
    z += 1.

    outputs: x.

    """)

    want = p.sol()

    have = p.newton(T=4)   # just to test iteration limit (gives lower precision answer)
    have.assert_equal(want, precision=3)

    have = p.newton()
    have.assert_equal(want)


#def test_cky():
#    from dyna.benchmarks.cky import CKY, PAPA_DATA
#    p = CKY().src + PAPA_DATA
#    want = p.sol()
#    have = p.newton()
#    have.assert_equal(want)


def test_nonlinear():

    p = Program("""

    g(3).
    g(4).

    goal += g(I) * g(I).

    a(0,0) += 1.
    a(0,1) += 2.
    a(1,0) += 3.
    a(1,1) += 4.

    b(I,K) += a(I,J) * a(J,K).

    """)


    d = p.newton()

    d.user_lookup('goal').assert_equal("""
    goal += 2.
    """)

    a = np.array([
        [1,2],
        [3,4],
    ])

    print(a @ a)

    d.user_lookup('b(I,K)').assert_equal("""
    b(0, 0) += 7.
    b(1, 0) += 15.
    b(0, 1) += 10.
    b(1, 1) += 22.
    """)


# x = a + b*x*x has the least solution (1 - sqrt(1-4ab)) / 2b.  With 4ab = 1 it is a double root, the hardest case.
@pytest.mark.parametrize('a, b', [(0.1, 1), (0.4, 0.6), (0.249999, 1), (0.25, 1), (0.5, 0.5), (1e-9, 1), (1e-5, 1e4), (2500, 1e-4),
                                  (0.1, 2.5), (0.3, 1/1.2), (0.7, 1/2.8), (0.123, 1/0.492), (0.3, 1/1.2 - 1e-9), (0.3, 1/1.2 - 1e-13)])
def test_quadratic_equation(a, b):
    p = Program([Rule(Term('x'), a), Rule(Term('x'), b, Term('x'), Term('x'))], inputs='', outputs='x.')
    [r] = p.newton()
    # The solution of a double root is only as exact as the square root of the rounding error.
    assert r.body[0] == pytest.approx(2*a / (1 + max(0, 1 - 4*a*b)**0.5), rel=1e-6 if 1 - 4*a*b < 1e-6 else 1e-9, abs=0)


def iterate(step, x):
    for _ in range(100000): x = step(*x)
    return x[0]


@pytest.mark.parametrize('src, want', [
    # a small number times a large one
    ('goal += 1000000 * x.  x += 0.0001 * y * y.  y += 0.01.', 0.01),
    ('goal += 1000000000 * x * x * y.  x += 0.00001.  y += 0.0001.', 0.00001),
    # mutual recursion
    ('goal += 0.1.  goal += y * y.  y += 0.2.  y += goal * y.', iterate(lambda x, y: (.1 + y*y, .2 + x*y), (0, 0))),
    # `t(X)` holds for every X, and `t(1)` and `t(2)` match it
    ('goal += t(1) * t(2) * t(3).  t(X) += 0.2.  t(X) += t(X) * t(X) * t(1).  t(2) += 0.1.',
     iterate(lambda g, s, t: (s*t*s, .2 + s**3, .3 + t*t*s), (0, 0, 0))),
    # paths, by joining two of them.  It is finite if the weight times the golden ratio is at most 1/4.
    ('goal += p(1,1).  p(X,Y) += 0.15 * e(X,Y).  p(X,Z) += p(X,Y) * p(Y,Z).  e(1,1). e(1,2). e(2,1).',
     iterate(lambda a, b, c, d: (.15 + a*a + b*c, .15 + a*b + b*d, .15 + c*a + d*c, c*b + d*d), (0, 0, 0, 0))),
])
def test_nonlinear_recursion(src, want):
    p = Program(src, inputs='', outputs='goal.')
    [r] = p.newton().user_query('goal')
    assert r.body[0] == pytest.approx(want, rel=1e-9, abs=0)


@pytest.mark.parametrize('src', [
    'x += 1.  x += 2*x.', 'x += 1.  x += x*x.', 'x += 0.3.  x += x*x.', 'x += 0.250001.  x += x*x.',
    'x += y*z.  y += 1.  y += 3*y.  z += 1.', 'x += 0.4.  x += y*y.  y += 0.4.  y += x*x.  x += x*y.',
    'x += p(1,1).  p(X,Y) += 0.16 * e(X,Y).  p(X,Z) += p(X,Y) * p(Y,Z).  e(1,1). e(1,2). e(2,1).',
])
def test_infinite_answers(src):
    p = Program(src + '  y1 += 2.  y1 += 0.5 * y1.', inputs='', outputs='x. y1.', semiring=NonNeg)
    chart = p.newton()
    [x], [y] = chart.user_query('x'), chart.user_query('y1')
    assert x.body == (float('inf'),) and y.body[0] == pytest.approx(4)          # and only what is infinite


def test_a_new_infinite_value_is_not_rounding_error():
    # The first step finds only x, and all its changes are infinite.
    p = Program('x += 1.  x += x.  y += x * x.  z += x * y.', inputs='', outputs='z.', semiring=NonNeg)
    p.newton().assert_equal(Program('x += ∞.  y += ∞.  z += ∞.', semiring=NonNeg))


def test_the_semiring_says_what_the_solution_is():
    p = Program('x += 1.  x += 2 * x.', inputs='', outputs='x.')
    assert p.lift_semiring(NonNeg).solve_linear().rules[0].body == (float('inf'),)
    assert p.lift_semiring(Float).solve_linear().rules[0].body == (-1,)


@pytest.mark.parametrize('src, want', [
    ('x += 3.  x += -0.5 * x.', 2),
    # The powers of this matrix go to zero.  Elimination has to get past the pivot 1.5.
    ('x += 1.  x += 1.5 * x.  x += -1 * y.  y += x.  y += -0.5 * y.', 6),
    ('x += 0.3.  x += -1 * x * x.', (-1 + 2.2**0.5) / 2),
    ('x += 0.3.  x += -1 * x * y.  y += 0.2.  y += x * x.', iterate(lambda x, y: (.3 - x*y, .2 + x*x), (0, 0))),
])
def test_negative_weights(src, want):
    [r] = Program(src, inputs='', outputs='x.').newton().user_query('x')
    assert r.body[0] == pytest.approx(want, rel=1e-12)


if __name__ == '__main__':
    from arsenal import testing_framework
    testing_framework(globals())
