"""A variable that gets no value is summed over all values.  And nothing, infinitely often, is nothing."""
import pytest
from dyna import Program

INF = float('inf')
DATA = 'w(1) += 2. w(2) += 3. e(1,1) += 5. e(1,2) += 7.'


def total(answer):
    "The value of the only item in `answer`."
    [r] = answer
    [v] = r.body
    return v


@pytest.mark.parametrize('src, want', [
    ('goal += (X = Y).', INF),
    ('goal += w(1) * (X = Y).', INF),
    ('goal += w(X) * (X = Y).', 5),
    ('goal += w(3) * (X = Y).  goal += w(1).', 2),
    ('goal += w(1) * (X = Y) * 0.  goal += w(1).', 2),
    ('goal += ∞ * 0.  goal += w(1).', 2),
    # some of these factors are zero for a while, or for good
    ('goal += f * g * g.  f += w(1) * (X = Y).  g += h.  h += w(1).', INF),
    ('goal += f * g.  goal += w(1).  f += w(1) * (X = Y).  g += w(1) * 0.', 2),
    ('goal += f * h(X) * 0.  goal += w(1).  f += w(1) * (X = Y).  h(X).', 2),
    ('goal += 0 * h(X) * f.  goal += w(1).  f += w(1) * (X = Y).  h(X).', 2),
    ('goal += 0 * f.  goal += w(1).  f += w(1) * (X = Y).', 2),
])
def test_every_solver(src, want):
    p = Program('inputs: w(_); e(_,_). outputs: goal. ' + src)
    charts = {'solver2': p.solver2()(DATA), 'p()': p(DATA), 'scc': p.scc_solver(data=Program(DATA)),
              'scc, by demand': p.scc_solver(data=Program(DATA), magic=True)}
    if 'h(X)' not in src: charts['solver'] = p.solver()(DATA)       # that one has only ground items
    for name, chart in charts.items():
        assert total(chart.user_query('goal')) == want, name


def test_constant_folding():
    assert len(Program('a += ∞ * 0 * w(X).  b += 0 * ∞.').constant_folding()) == 0


def test_infinity_as_a_factor_of_a_body():
    [r] = Program('goal += (X = Y).').run_builtins()
    assert r.body == (INF,)
