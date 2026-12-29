"""Programs without a semiring: the numerals are symbols, and `lift_semiring` gives them a meaning."""
import pytest
from semirings import Free, MaxTimes, MinPlus, NonNeg

from dyna import Program
from dyna.exceptions import DynaParserException

F = Free.lift
one = Free.one


def value(src):
    [r] = Program(f'x += {src}.').constant_folding().rules
    return r.body[0]


@pytest.mark.parametrize('src, want', [
    ('2 * 3',             F(2) * F(3)),
    ('(2 + 3) * 4',       (F(2) + F(3)) * F(4)),
    ('0.5^* * 2',         F(0.5).star() * F(2)),
    ('2 * 0.5^*',         F(2) * F(0.5).star()),
    ('(2 * 3)^*',         (F(2) * F(3)).star()),
    ('3#2',               F(2) + F(2) + F(2)),
    ('2#3 * 4',           F(3) * F(4) + F(3) * F(4)),
    ('∞#2',               Free.multiple(float('inf')) * F(2)),
    ('()',                one),
    ('2#()',              one + one),
])
def test_constants(src, want):
    assert value(src) == want
    assert value(repr(want)) == want         # what we print can be read


def test_one_is_not_the_numeral_1():
    assert value('1') != one
    assert Program('x.').lift_semiring(MinPlus).solve().rules[0].body[0].cost == 0
    assert Program('x += 1.').lift_semiring(MinPlus).solve().rules[0].body[0].cost == 1


@pytest.mark.parametrize('src', ['x += -2#f(1).', 'x += N#f(N).', 'x += 0.5#2.'])
def test_errors(src):
    with pytest.raises(DynaParserException): Program(src)


def test_inside_an_item_these_are_terms():
    p = Program('goal += f(a^*, 2#b, (), I^0).')
    assert Program(p.plaintext()) == p


@pytest.mark.parametrize('src', [
    'goal += 2*3*f(1).  f(1) += 1.',       # constant folding used to multiply 2 and 3
    'goal += 0*f(1).  f(1) += 5.',         # ... and to drop this rule
    'goal += a.  a += 2.  a += 3.',
    'goal += f(Y)*Y.  f(3) += 2.  f(4) += 5.',
    'goal += 2#f(X)*3.  f(X) += 0.5.',
])
@pytest.mark.parametrize('S', [NonNeg, MaxTimes, MinPlus])
def test_the_semiring_can_be_chosen_late(src, S):
    p = Program(src, inputs='', outputs='goal.')
    want = p.lift_semiring(S).agenda().user_query('goal')
    p.constant_folding().lift_semiring(S).agenda().user_query('goal').assert_equal(want)
    p.agenda().lift_semiring(S).user_query('goal').assert_equal(want)


@pytest.mark.parametrize('S', [NonNeg, MaxTimes, MinPlus])
def test_share_constants(S):
    p = Program('x += 0.3.  x += 0.5*x*y.  y += 0.2.  y += 0.7*x*x.', inputs='', outputs='x.').newton(T=4)
    q = Program(p.share_constants().plaintext())
    assert len(q.plaintext()) < 5000                    # written out, it has more than 200,000 characters
    q.lift_semiring(S).newton().user_query('x').assert_equal(p.lift_semiring(S).user_query('x'))


def test_star_of_an_item_is_recursion():
    p = Program('goal += (2*f(1) + 3)^* * g.')
    [s] = {r.head.fn for r in p} - {'goal'}
    assert p == Program(f'goal += {s} * g.  {s}.  {s} += 2 * f(1) * {s}.  {s} += 3 * {s}.')
    assert p.plaintext() == 'goal += (2 * f(1) + 3)^* * g.'


def test_two_programs_with_a_star_do_not_mix():
    p = Program('x += a^*.') + Program('y += a^*.  a += 0.5.')
    chart = p.lift_semiring(NonNeg).newton()
    for x in 'xy': chart.user_query(x).assert_equal(Program(f'{x} += 2.', semiring=NonNeg))


@pytest.mark.parametrize('src', [
    '$star1.  $star1 += a * $star1.  $star1 += b.  x += $star1.',                              # one more rule
    '$star1.  $star1 += a * $star1.  x += $star1.  y += $star1.',                              # used twice
    '$star1.  $star1 += $star2 * $star1.  $star2.  $star2 += $star1 * $star2.',                # below itself
    '$star1.  $star1 += $star1 * $star1.  x += $star1.',
    '$star1.  $star1 += a * $star1.  x += $star1.  output: $star1.',
])
def test_what_is_printed_as_a_star_is_one(src):
    p = Program(src)
    assert '^*' not in p.plaintext() and len(Program(p.plaintext())) == len(p)


def test_only_without_variables():
    with pytest.raises(DynaParserException, match='variable'): Program('x += f(X)^*.')
