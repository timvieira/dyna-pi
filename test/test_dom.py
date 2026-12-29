"""No step may lose a variable that a rule sums over (`dyna/dom.py`, `docs/dom.md`)."""
import ast
from math import isfinite
from pathlib import Path

import pytest
import dyna
from semirings import Float
from dyna import Program, Rule, Term, Var, Boolean, MaxTimes, fresh, unify
from dyna.dom import evaluate_dom, is_dom, is_tidy, sum_over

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


def test_derive():
    [r], [s] = Program('goal += f(X) * w(Y).'), Program('f(A) += w(A) * e(B,B).')
    assert r.derive(r.head, r.body[1]).same(Program('goal += w(Y) * $dom(X).').rules[0])
    assert r.derive(r.head, using=[s]).same(Program('goal += $dom(X) * $dom(Y) * $dom(A) * $dom(B).').rules[0])


# The functions in these files that call `Rule` directly.  Is yours missing here?  Use `Rule.derive`,
# which cannot lose a variable.  Or add it, if it makes a rule from scratch or keeps every subgoal.
CALLS_RULE = {
    'program.py': {
        # these keep every subgoal
        'hook', '_loop_absorption', 'linearize', 'normalize_unification2', '_useful', 'constant_folding_rhs',
        # these make rules from scratch, or programs that are only analyzed or solved
        '_parse', 'update', '_update_bucket', 'guess_rule_id', 'd', 'assert_equal_query', '_separate_data', 'scc_solver',
        'user_lookup', 'lookup', 'generic_input_type_bindings', 'magic_templates', 'add', '__init__',
    },
    'analyze/abbreviate.py': {'__init__', '__head_types', 'values'},      # for inputs, recovery and types.  The new rules use `sum_over`
    'transform/lct.py': {'add_rule', '__init__'},
    'transform/slash.py': {'add_rule', '__init__'},
    'transform/share.py': {'__init__'},           # new definitions of constants, without variables
}


def test_who_builds_rules_directly():
    root = Path(dyna.__file__).parent
    for path in [root/'program.py', root/'analyze/abbreviate.py', *sorted((root/'transform').glob('*.py'))]:
        found = {f.name for f in ast.walk(ast.parse(path.read_text())) if isinstance(f, ast.FunctionDef)
                 for c in ast.walk(f) if isinstance(c, ast.Call) and getattr(c.func, 'id', None) == 'Rule'}
        assert found == CALLS_RULE.get(str(path.relative_to(root)), set())


def test_steps_keep_it_tidy():
    "Nothing else mentions the variable of a `$dom`, so no step can bind it or mention it."
    p = program('goal += f(X,Y) * w(X) * $dom(Z).  f(A,A) += g(A,B).  f(A,B) += w(A) * $dom(C).  g(A,B) += (A = B) * w(1).')
    d = p.define('h(X) += w(X) * $dom(C).')
    for q in [p, p.unfold(0, 0), p.unfold(0, 0).unfold(0, 0), p.snap_unifications(), p.run_builtins(), p.abbreviate(), p.elim(1),
              p.hook(0, [0, 1]), p.hook(0, [0, 2]), p.linearize(), p.normalize_unification2(), p.constant_folding(), *d.partial_megafolds(defs=d)]:
        assert all(map(is_tidy, q))
        q.fresh()                                            # a transformed program checks it, too
    X = Var('X')
    with pytest.raises(AssertionError, match='redundant'):
        Program([Rule(Term('f', X), Term('$dom', X))]).fresh()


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
    for x in (Term('$dom', Var('X')), Term('$dom', 3), Term('$dom', Term('g', Var('X'), 3))):
        [r] = p.lookup(x)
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
    "`$dom` is not one of the unknowns.  (Infinity is one in this semiring.  For numbers, these two return nan.)"
    p = Program('goal += f(X) * $dom(Y).  f(1) += 0.25.  f(2) += 0.5 * $dom(Z).', inputs='', outputs='goal.').lift_semiring(MaxTimes)
    assert total(solve(p).user_query('goal')).score == 0.5
    p = Program('goal += 2 * $dom(X).', inputs='', outputs='goal.')
    assert not isfinite(total(solve(p).user_query('goal')))


def test_evaluate_dom():
    "Also if the rule is not tidy."
    f, X, Y = Term('f', Var('X')), Var('X'), Var('Y')
    def value(head, *body): return evaluate_dom(Rule(head, *body), Float).body
    X = f.args[0]
    assert value(f, 2.0, Term('$dom', X)) == (2.0,) == value(f, 2.0, Term('$dom', 3))
    assert value(Term('g'), f, Term('$dom', X)) == (f,)
    assert value(Term('g'), 2.0, Term('$dom', Y)) == (2.0, INF)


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


def test_equal_rules_have_equal_types():
    a, b = (program(f'goal += f(X).  f(X) += w(1){dom}.') for dom in ('', ' * $dom(X)'))
    a, b = a.abbreviate(), b.abbreviate()
    assert len(a.types.chart) == len(b.types.chart)
    assert all(s.same(t) for s, t in zip(a.types.chart, b.types.chart))
    assert a == b
