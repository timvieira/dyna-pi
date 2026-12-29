"""The solution of a program without a semiring is a formal power series."""
import math

import pytest
from semirings import Free, MaxTimes, MinPlus, NonNeg, truncated

from dyna import Program

F = Free.lift
CATALAN = 'x += 0.3.  x += 0.5 * x * x.'
LINEAR = 'x += 0.3.  x += 0.5 * x.'


def test_coefficients_count_derivations():
    t = Program(CATALAN).series('x').truncate(9).terms
    assert sorted((len(m), c) for m, c in t.items()) == [(1, 1), (3, 1), (5, 2), (7, 5), (9, 14)]


@pytest.mark.parametrize('src, want', [
    (LINEAR,                                        F(0.5).star() * F(0.3)),
    ('x += 0.3.  x += x.',                          Free.multiple(math.inf) * F(0.3)),     # a cycle that uses no symbol
    ('x += f(X).  f(X) += 2.',                      Free.multiple(math.inf) * F(2)),
    ('x += y * y.  y += 2.  y += 0.5 * y.',         F(0.5).star() * F(2) * F(0.5).star() * F(2)),
    ('x += y.',                                     Free.zero),
    ('x += f(Y) * Y.  f(3) += 2.  f(4) += 5.',      F(2) * F(3) + F(5) * F(4)),
    (CATALAN,                                       None),
])
def test_exact(src, want):
    s = Program(src).series('x')
    if want is None: assert s.exact() is None
    else:            assert s.exact().metric(want) == 0 and s.truncate(6) == want.map(truncated(6))


@pytest.mark.parametrize('src', [CATALAN, LINEAR, 'x += 0.3.  x += 0.5*x*y.  y += 0.2.  y += 0.7*x*x.', 'x += 0.3.  x += x.'])
@pytest.mark.parametrize('S', [NonNeg, MaxTimes, MinPlus])
def test_lift(src, S):
    x = Program(src).series('x')
    want = S.sum(r.body[0] for r in Program(src).lift_semiring(S).newton().user_query('x'))
    S.assert_equal(x.lift_semiring(S), want)
    y = Program(LINEAR).series('x')            # the same names, but another program
    S.assert_equal((x + y).lift_semiring(S), x.lift_semiring(S) + y.lift_semiring(S))
    S.assert_equal((x * y).lift_semiring(S), x.lift_semiring(S) * y.lift_semiring(S))
    S.assert_equal(x.star().lift_semiring(S), S.star(x.lift_semiring(S)))


@pytest.mark.parametrize('a, b, want', [
    ('x += 0.3.  x += 0.3*0.5.  x += 0.3*0.5*0.5.', LINEAR, 2**-4),            # the first difference has degree 4
    ('x.  x.  x.', 'x.  x.  x.  x.  x.', 1/4),                                 # three copies or five
    ('x.  x.  x.', 'x.  x += x.', 1/4),                                        # or infinitely many
    (LINEAR, 'x += 0.3 * s.  s.  s += s * 0.5.', 0),
    (CATALAN, 'x += 0.3.  x += y * x.  y += x * 0.5.', 2**-11),                # not known to be equal.  This is the bound
    ('x += 2*3.', 'x += 3*2.', 0),
    ('x += 2*3.', 'x += 6.', 1/2),
])
def test_metric(a, b, want):
    assert Program(a).series('x').metric(Program(b).series('x'), tol=2**-10) == want


def test_print():
    assert repr(Program(LINEAR).series('x')) == '0.5^* * 0.3'
    assert repr(Program(CATALAN).series('x')).startswith('0.3 + 0.3*0.3*0.5 + 2#') and repr(Program(CATALAN).series('x')).endswith(' + ...')
