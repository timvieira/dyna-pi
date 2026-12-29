"""
What makes the solvers fast: matching, the indexes of the chart, and the order of the agenda.
"""
import random
import signal

import pytest
from arsenal.robust import Timeout

from dyna import Program, SolverLimitation, Subst, Term, Var, canonicalize, fresh, term_vars, unify
from dyna.execute.chart import Chart
from dyna.term import bind, match_ground, undo


def random_term(rng, vs, depth=2):
    r = rng.random()
    if vs and r < .4: return rng.choice(vs)
    if depth == 0 or r < .7: return rng.choice(['a', 'b', 1, 2])
    return Term(rng.choice('fg'), *(random_term(rng, vs, depth-1) for _ in range(rng.randint(0, 2))))


def test_unification():
    "`unify` agrees with `Subst.mgu`, and it leaves no variable bound."
    rng = random.Random(0)
    yes = no = 0
    for _ in range(3000):
        vs = [Var(x) for x in 'XYZ']
        x, y = Term('h', *(random_term(rng, vs) for _ in 'ab')), Term('h', *(random_term(rng, vs) for _ in 'ab'))
        s = Subst().mgu(x, y)
        want = s is not Subst.FAIL and canonicalize(s(x))
        n = 0
        for _ in unify(x, y):
            n += 1
            assert x == y
            assert canonicalize(x) == want
        assert n == (s is not Subst.FAIL)
        yes += n; no += 1 - n
        assert not any(v.is_bound() for v in vs)

        g = Term('h', *(random_term(rng, []) for _ in 'ab'))
        a, b = [], []
        A = bind(x, g, a) and canonicalize(x)
        undo(a)
        B = match_ground(x, g, b) and canonicalize(x)
        undo(b)
        assert A == B
        assert not any(v.is_bound() for v in vs)
    assert yes > 100 and no > 100


def test_unify_undoes_its_bindings():
    X, Y = Var('X'), Var('Y')
    for _ in unify(Term('f', X, 1), Term('f', 2, Y)): break        # we did not finish
    assert not X.is_bound() and not Y.is_bound()
    with pytest.raises(KeyError):
        for _ in unify(X, 1): raise KeyError()
    assert not X.is_bound()
    assert list(unify(Term('f', X, X), Term('f', 1, 2))) == [] and not X.is_bound()
    assert list(unify(X, Term('f', X))) == []


@pytest.mark.parametrize('ground', [True, False])
def test_chart_lookup(ground):
    "The indexes find what a scan of the whole chart finds, also when items are added later."
    rng = random.Random(ground)
    for _ in range(60):
        chart, found = Chart(), 0
        for step in range(40):
            vs = [] if ground else [Var('X'), Var('Y')]
            item = Term(rng.choice('pq'), *(random_term(rng, vs, 1) for _ in range(rng.randint(1, 2))))
            chart[canonicalize(item)] = step
            vs = [Var('U'), Var('V')]
            q = Term(rng.choice('pq'), *(random_term(rng, vs, 1) for _ in range(rng.randint(1, 2))))
            was = rng.choice([None, (rng.choice(list(chart)), -1), (rng.choice(list(chart)), None)])
            want = []
            for x, v in chart.items():
                for _ in unify(fresh(x), q):
                    if was is not None and x == was[0]: v = was[1]
                    if v is not None: want.append((v, canonicalize(q)))
            have = [(v, canonicalize(q)) for v in chart.lookup(q, was)]
            assert sorted(have, key=str) == sorted(want, key=str)
            assert not term_vars(q) - {*vs}
            found += len(want)
        assert found


def test_tuples_in_items():
    "What we store is a snapshot, also inside of tuples."
    for solver in [1, 2]:
        s = Program('')._solver_for(solver)(Program(''))
        X = Var('X')
        for _ in unify(X, 1): s.update(Term('p', (X, (X, 2))), 1.)
        s._forward_chaining()
        assert list(s.chart) == [Term('p', (1, (1, 2)))]
        assert list(s.lookup_vals(Term('p', (X, Var('Y'))))) == [1.]
        assert not X.is_bound()
    X, Y = Var('X'), Var('Y')
    assert canonicalize(Term('p', (X, Y), X)) == canonicalize(Term('p', (Y, X), Y)) != canonicalize(Term('p', (X, Y), Y))


@pytest.mark.skipif(not hasattr(signal, 'setitimer'), reason='needs timers')
def test_interruptions():
    "After a timeout, we can still query what is there, and our program is as before."
    p = Program('p(X,Y) += e(X,Y). p(X,Z) += p(X,Y) * e(Y,Z). q(X,Y) += g(X) * p(Y,Y). g(X).'
                + ' '.join(f'e({i},{j}) += .1.' for i in range(8) for j in range(8)))
    before = [canonicalize(r) for r in p]
    interrupted = 0
    for i in range(60):
        s = p.solver2()
        def stop(*_): raise Timeout()
        old = signal.signal(signal.SIGALRM, stop)
        try:
            signal.setitimer(signal.ITIMER_REAL, .0005 * (i + 1))
            s()
        except Timeout:
            interrupted += 1
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old)
        assert [canonicalize(r) for r in p] == before
        if s.interrupted:
            for q in [Term('p', Var(), Var()), Term('p', 1, Var()), Term('e', Var(), 2), Term('q', Var(), 3)]:
                want = {canonicalize(x): v for x, v in s.chart.items() for _ in unify(fresh(x), q)}
                assert len(list(s.chart.lookup(q))) == len(want)
    assert interrupted > 10


def test_items_wait_in_line():
    """An item that is waiting keeps its place when it gets another update.

    It used to go to the end of the line.  Then this took 100 times as many steps, and the result was less precise."""
    n, w = 10, .06
    p = Program('p(X,Y) += e(X,Y). p(X,Z) += p(X,Y) * e(Y,Z).'
                + ' '.join(f'e({i},{j}) += {w}.' for i in range(n) for j in range(n)))
    for solver in [1, 2]:
        s = p(solver=solver)
        for x, v in s.chart.items():
            if x.fn == 'p': assert abs(float(v) / (w / (1 - n*w)) - 1) < 1e-6
        assert s.pops < 40 * n * n


def test_solvers_agree():
    "The solvers are the same, except that one refuses items with variables."
    p = Program('goal(X) += f(X,Y) * f(Y,X). f(1,2) += 2. f(2,1) += 3. f(X,Y) += g(X) * g(Y). g(1). g(3).')
    assert p(solver=1).chart == p(solver=2).chart == p().chart
    assert p(solver=1).prefix_firings == p(solver=2).prefix_firings

    p = Program('f(X,X) += 2. goal += f(1,Y).')
    with pytest.raises(SolverLimitation):
        p(solver=1)
    assert p().user_query('goal').metric(Program('goal += 2.')) == 0


def test_solvers_do_not_bind_our_variables():
    "Not even if they stop in the middle."
    p = Program('goal += f(X,Y) * f(Y,Z). f(1,2). f(2,3).')
    s = p.solver2()
    s.load_data('')
    for r in p: s.init_rule(r)
    a = canonicalize(Term('f', 1, 2))
    s.chart[a] = 1.
    s.chart[canonicalize(Term('f', 2, 3))] = 1.
    steps = s.drive_rules(a, None, 1.)
    next(steps)
    assert all(not v.is_bound() for r in p for v in term_vars(r)) and len(term_vars(p.rules[0])) == 3
