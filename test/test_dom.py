"""No step may lose a variable that a rule sums over (`dyna/dom.py`, `docs/dom.md`)."""
import pytest
from semirings import Float
from dyna import Program, Rule, Term, Var, Boolean, MaxTimes, fresh, unify
from dyna.analyze.rewrites import Rewrites
from dyna.dom import is_dom, sum_over

INF = float('inf')
DATA = 'w(1) += 2. w(2) += 3. e(1,1) += 5. e(1,2) += 7.'
HEAD = 'inputs: w(_); e(_,_). outputs: goal. '


def program(src): return Program(HEAD + src)


def rules(p, fn='goal'): return Program([r for r in p if r.head.fn == fn])


# ---- writing it

def test_sum_over():
    X, Y, Z = Var('X'), Var('Y'), Var('Z')
    f = Term('f', X)
    assert list(sum_over([X, Y], Term('h', Y), f).body) == [f]                       # the head mentions Y
    assert list(sum_over([X, Term('g', Z, Z)], Term('h'), f).body) == [f, Term('$dom', Z)]
    once = sum_over([Z], Term('h'), f)
    assert sum_over([Z], once.head, *once.body).body == once.body                    # once is enough


def test_sum_over_follows_bindings():
    X, Y = Var('X'), Var('Y')
    for _ in unify(X, Term('$dom', Y)):
        assert is_dom(X)
    for _ in unify(X, 3):
        assert len(sum_over([X], Term('h')).body) == 0                               # X has a value: no sum
    for _ in unify(X, Term('g', Y)):
        assert fresh(sum_over([X], Term('h'))).same(Program('h += $dom(Y).').rules[0])


# ---- the laws, as equality of rules

@pytest.mark.parametrize('a, b, equal', [
    ('goal += w(X) * $dom(X).', 'goal += w(X).', True),
    ('f(X) += w(1) * $dom(X).', 'f(X) += w(1).', True),
    ('goal += $dom(X) * $dom(X).', 'goal += $dom(X).', True),
    ('goal += $dom(g(X,Y)) * w(1).', 'goal += w(1) * $dom(Y) * $dom(X).', True),
    ('goal += w(1) * $dom(3).', 'goal += w(1).', True),
    ('goal += w(1) * $dom(X).', 'goal += w(1).', False),
    ('goal += w(X) * $dom(Y).', 'goal += w(X).', False),
    ('goal += w(1) * $dom(X) * $dom(Y).', 'goal += w(1) * $dom(X).', False),
])
def test_equal_rules(a, b, equal):
    [a], [b] = Program(a), Program(b)
    assert a.same(b) is equal and b.same(a) is equal
    assert (hash(a.signature) == hash(b.signature)) or not equal


# ---- steps

@pytest.mark.parametrize('src, want', [
    ('goal += f(A,B).  f(X,X) += w(1).', 'goal += w(1) * $dom(X).'),
    ('goal += f(A,B).  f(X,Y) += w(1).', 'goal += w(1) * $dom(X) * $dom(Y).'),
    ('goal += f(A,B) * w(A).  f(X,X) += w(1).', 'goal += w(1) * w(A).'),
    ('goal += f(g(A)).  f(X) += w(1).', 'goal += w(1) * $dom(A).'),
    ('goal += f(A).  f(g(X,Y)) += w(X).', 'goal += w(X) * $dom(Y).'),
    ('goal += f(A).  f(X) += w(X).  f(1) += w(2).  f(X).', 'goal += w(X).  goal += w(2).  goal += $dom(X).'),
    ('goal += f(1).  f(X) += w(2).', 'goal += w(2).'),
    ('goal += f(A).  f(X) += w(1) * $dom(X) * $dom(Y).', 'goal += w(1) * $dom(X) * $dom(Y).'),
    ('goal(A) += f(A).  f(X) += w(1).', 'goal(X) += w(1).'),
])
def test_unfold(src, want):
    assert rules(program(src).unfold(0, 0)) == Program(want)


@pytest.mark.parametrize('src, want', [
    ('goal += w(1) * (X = Y).', 'goal += w(1) * $dom(X).'),
    ('goal += w(X) * (X = Y).', 'goal += w(X).'),
    ('goal += w(1) * (X = 3).', 'goal += w(1).'),
    ('goal += w(1) * (g(X,Y) = Z).', 'goal += w(1) * $dom(X) * $dom(Y).'),
    ('goal += w(1) * (X = Y) * (Y = Z).', 'goal += w(1) * $dom(X).'),
    ('f(X) += w(1) * (X = Y).', 'f(X) += w(1).'),
])
def test_equations(src, want):
    p = program(src)
    for q in (p.snap_unifications(), p.run_builtins()):
        q.constant_folding().assert_equal(Program(want).constant_folding())


def test_eliminate_a_rule():
    p = program('goal += f(X).  goal += f(X) * w(X).  f(X) += w(1).')
    want = Program('goal += w(1) * $dom(X).  goal += w(1) * w(X).')
    p.elim(2).prune_very_fast().constant_folding().assert_equal(want.constant_folding())


def test_dom_is_one():
    p = Program('goal += w(X).')
    for x in ('$dom(X)', '$dom(3)', '$dom(g(X,3))'):
        [r] = p.lookup(Program(f'goal += {x}.').rules[0].body[0])
        assert r.body == (1.0,)


def test_transformations_do_not_ask_for_infinity():
    "In some semirings, such as polynomials, adding up infinitely many ones does not end."
    class NoInfinity(Float):
        @classmethod
        def multiple(cls, m): raise AssertionError('does not end')
    p = Program(HEAD + 'goal += f(A,B) * w(C) * (C = D).  f(X,X) += w(1).', semiring=NoInfinity)
    for q in (p.unfold(0, 0), p.snap_unifications(), p.run_builtins(), p.abbreviate()):
        assert len(q.constant_folding()) > 0


# ---- the value

def total(answer):
    "The value of the only item in `answer`."
    [r] = answer
    [v] = r.body
    return v


def values(p, data=DATA, **kw):
    "What each way of evaluating the program says about `goal`."
    d = Program(data, **kw)
    q = Program([*p, *d], inputs='', outputs='goal.', **kw)
    return {
        'solver2': p.solver2()(d), 'p()': p(d), 'scc': p.scc_solver(data=d), 'scc, by demand': p.scc_solver(data=d, magic=True),
        'fc': q.fc(max_iter=20), 'agenda': q.agenda(), 'seminaive': q.seminaive(),
    }


@pytest.mark.parametrize('src, want', [
    ('goal += w(1) * $dom(X).', INF),
    ('goal += $dom(X) * w(X).', 5),
    ('goal += w(1) * $dom(g(X,3)).', INF),
    ('goal += w(1) * $dom(3).', 2),
    ('goal += w(1) * (X = Y).', INF),
    ('goal += f(A,B).  f(X,X) += w(1).', INF),
    ('goal += f(A,B) * w(A).  f(X,X) += w(1).', 10),
    ('goal += f(X) * w(X).  f(X) += w(1) * $dom(X).', 10),
    ('goal += w(3) * $dom(X).  goal += w(1).', 2),
    ('goal += w(1) * $dom(X) * 0.  goal += w(1).', 2),
    ('goal += f * g * g.  f += w(1) * $dom(X).  g += h.  h += w(1).', INF),          # g is zero for a while
    ('goal += f * g.  goal += w(1).  f += w(1) * $dom(X).  g += w(1) * 0.', 2),
    ('goal += f * h(X) * 0.  goal += w(1).  f += w(1) * $dom(X).  h(X).', 2),
    ('goal += 0 * h(X) * f.  goal += w(1).  f += w(1) * $dom(X).  h(X).', 2),
    ('goal += 0 * f.  goal += w(1).  f += w(1) * $dom(X).', 2),
    ('goal += ∞ * 0.  goal += w(1).', 2),
    ('goal += (X = Y).', INF),
])
def test_every_solver(src, want):
    for name, chart in values(program(src)).items():
        assert total(chart.user_query('goal')) == want, name


def test_the_solver_for_range_restricted_programs():
    p = program('goal += w(1) * (X = Y).  goal += w(X) * w(Y) * $dom(Z).')
    assert total(p.solver()(DATA).user_query('goal')) == INF


def test_range_restriction():
    assert not Program('f(X) += w(1) * $dom(X).').is_range_restricted()              # `$dom` gives X no value
    assert Program('goal += w(1) * $dom(X).').is_range_restricted()


@pytest.mark.parametrize('semiring, one', [(Boolean, Boolean.one), (MaxTimes, MaxTimes.one)])
def test_idempotent_semirings(semiring, one):
    "Infinitely many times the same is still the same."
    p = Program(HEAD + 'goal += w(1) * $dom(X).', semiring=semiring)
    data = Program([Rule(Term('w', 1), one)], semiring=semiring)
    assert p.solver2()(data).user_query('goal').rules[0].body == (one,)
    [r] = Program([Rule(Term('goal'), Term('$dom', Var('X')))], semiring=semiring).constant_folding()
    assert r.body == (one,)


@pytest.mark.parametrize('solve', [Program.newton, Program.solve_linear])
def test_algorithms_with_unknowns(solve):
    "`$dom` is not one of the unknowns.  (With an infinite value, these two return nan.)"
    p = Program('goal += 2 * f(X) * $dom(X).  goal += 3 * $dom(3).  f(1) += 1.  f(2) += 0.5 * f(1).', inputs='', outputs='goal.')
    assert total(solve(p).user_query('goal')) == 6
    assert total(solve(Program('goal += 2 * $dom(X).', inputs='', outputs='goal.')).user_query('goal')) != 2


def test_it_costs_nothing():
    [a, b] = Program('goal += w(X) * $dom(Y).  goal += w(X).')
    assert a.analyzer.degree == b.analyzer.degree == 1
    assert a.analyzer.can_elim == b.analyzer.can_elim


# ---- folding

@pytest.mark.parametrize('src, defs, want', [
    # the definition says `$dom` where it need not
    ('goal += w(X) * e(X,Y).', 'f(X) += $dom(X) * w(X).', 'goal += f(X) * e(X,Y).'),
    ('goal += w(X) * e(X,Y).', 'f(X,Y) += w(X) * $dom(Y).', 'goal += f(X,"junk") * e(X,Y).'),
    ('goal += $dom(X) * w(X) * e(X,Y).', 'f(X) += w(X).', 'goal += f(X) * e(X,Y).'),
    # both sum over a variable that nothing mentions
    ('goal += w(X) * $dom(Z) * e(X,Y).', 'f(X) += w(X) * $dom(Z).', 'goal += f(X) * e(X,Y).'),
    ('goal += w(X) * $dom(Z).', 'f(X) += w(X).', 'goal += f(X) * $dom(Z).'),
    ('goal += w(X) * $dom(g(Z)).', 'f += w(X) * $dom(Z).', 'goal += f.'),
])
def test_fold(src, defs, want):
    p = program(src)
    d = p.define(defs)
    [q] = [q for q in d.partial_megafolds(defs=d) if rules(q) == Program(want)]
    assert q.safe_by_smt
    assert q.u == d


@pytest.mark.parametrize('src, defs, wrong', [
    ('goal += e(Y,Y) * w(Y).', 'f(T) += e(V,T).', 'goal += f(Y) * w(Y).'),           # V is not a variable of its own
    ('goal += w(X).', 'f(Y) += w(X).', 'goal += f(Y).'),                             # sums over Y as well
    ('goal += w(X) * $dom(Z).', 'f += w(X).', 'goal += f.'),                         # loses Z
    ('goal += w(X).', 'f += w(X) * $dom(Z).', 'goal += f.'),
])
def test_wrong_folds(src, defs, wrong):
    d = program(src).define(defs)
    assert not any(rules(q) == Program(wrong) for q in d.partial_megafolds(defs=d))
    [r] = Program(wrong)
    assert not any(q.partially_safe for q in d.folds_by(r=r, js=0, defs=d))


def test_a_fold_says_which_factors_it_replaced():
    "The positions are those in the two bodies as they were written."
    [r], [d] = Program('goal += $dom(3) * w(X) * $dom(X) * i(Z) * e(X,Y).'), Program('f(X) += $dom(X) * e(X,Y) * w(X).')
    [t] = r.open_folds_by(d)
    assert t.close().same(Program('goal += f(X) * i(Z).').rules[0])
    assert t.align == {1: 2, 4: 1} and list(t.remaining) == [3]


def test_a_definition_without_factors_is_not_proposed():
    p = program('goal += w(X).').define('f(X) += $dom(X).')
    assert not list(p.partial_megafolds(defs=p))


def test_constant_folding():
    "Infinity is written only if nothing else is left."
    p = Program("""
        a += 2 * $dom(X) * w(Y) * 3.   c += $dom(X) * 0 * w(Y).   d += $dom(X) * 0.
        e += w(Y) * $dom(Y) * 2.       f(X) += 2 * $dom(X).    g += 0 * $dom(X).
    """).constant_folding()
    want = Program('a += 6 * w(Y) * $dom(X).  e += 2 * w(Y).  f(X) += 2.')
    assert len(p) == 3 and all(any(r.same(s) for s in want) for r in p)
    assert len(Program('a += 0.00000001 * w(Y) * $dom(X).').constant_folding()) == 1       # small, but infinitely often
    [b] = Program('b += 2 * $dom(X) * 3.').constant_folding()
    assert b.body == (INF,)


# ---- abbreviation

def value(p): return total(p.solver2()(DATA).user_query('goal'))


@pytest.mark.parametrize('src, want', [
    ('goal += f(A,B).  f(X,X) += w(1).', INF),
    ('goal += f(A,B) * w(A).  f(X,X) += w(1).', 10),
    ('goal += f(X) * w(2) * $dom(Y).  f(X) += w(X).', INF),
    ('goal += h(1).  h(X) += f(X,Y).  f(X,Y) += w(1).', INF),                        # Y is summed, X is not
    ('goal += h(1).  h(X) += f(X,Y) * w(Y).  f(X,Y) += w(1).', 10),
    # `a` gives Y a value, although only a part of the argument of `w`
    ('goal += p(X) * e(1,X).  p(Y) += a(Y) * i(Y).  a(Y) += w(g(Y)).  a(Y) += w(Y).  i(Z).', 2*5 + 3*7),
])
def test_abbreviate(src, want):
    p = program(src)
    assert value(p) == value(p.abbreviate()) == want


def test_abbreviate_an_input_with_a_free_argument():
    "`w(X,1)` has the same value for every X.  The new relation has that value, and not the sum of them all."
    p = Program('inputs: w(_,_); e(_). outputs: goal. goal += w(X,1) * e(X).')
    types = p.type_analysis(input_type='w(X,Y) += $free(X) * $bound(Y).  e(X) += $bound(X).  inputs: n(_).')
    data = 'w(X,1) += 2.  e(1) += 5.  e(2) += 7.'
    for q in (p, p.abbreviate(types=types)):
        assert total(q.solver2()(data).user_query('goal')) == 24


def test_equal_rules_have_equal_types():
    a, b = (program(f'goal += f(X).  f(X) += w(1){dom}.') for dom in ('', ' * $dom(X)'))
    a, b = a.abbreviate(), b.abbreviate()
    assert len(a.types.chart) == len(b.types.chart)
    assert all(s.same(t) for s, t in zip(a.types.chart, b.types.chart))
    assert a == b


def test_the_parts_of_a_known_value_are_known():
    [r] = Program('a(X,Y) += $bound(g(X,h(Y))).')
    [want] = Program('a(X,Y) += $bound(X) * $bound(Y).')
    assert Rewrites('')(r).same(want)


@pytest.mark.parametrize('head, ok', [('f(X,Y)', True), ('f(X,X)', False), ('f(3,Y)', False), ('f(g(X),Y)', False)])
def test_only_separate_variables_are_dropped(head, ok):
    "`f(X,X) += w(1)` says nothing about `f(1,2)`."
    p = program('goal += f(X,Y).  f(X,Y) += w(1).').abbreviate()
    [t] = [t for t in p.types.chart if t.head.fn == 'f']
    [r] = Program(f'{head} += w(1).')
    r.i = t.i
    check = p._Abbreviate__check_dropped
    if ok: check(r, Rule(Term('f_0')))
    else:
        with pytest.raises(AssertionError, match='cannot drop'):
            check(r, Rule(Term('f_0')))


def test_abbreviate_checks_what_it_drops(monkeypatch):
    "Whatever the type analysis says, an argument that the rule mentions is not dropped."
    p = program('goal += p(X) * e(1,X).  p(Y) += a(Y) * i(Y).  a(Y) += w(g(Y)).  i(Z).')
    p.abbreviate()
    monkeypatch.setattr(Rewrites, '_propagation_hook_bound', staticmethod(lambda cp, driver: None))
    with pytest.raises(AssertionError, match='cannot drop'):
        p.abbreviate()
