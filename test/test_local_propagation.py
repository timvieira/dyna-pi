"""
Constraint propagation that runs definitions in both directions, but only for terms that occur.  The claims are in
`docs/local-propagation.md`.
"""
import os
import random
import subprocess
import sys
from itertools import product

import pytest

from dyna import Program, Rule, Subst, Term, Var, term_vars
from dyna.analyze.rewrites import Rewrites
from dyna.analyze.types import truncate_term
from dyna.propagate import ConstraintPropagation, Definitions, FAIL, subterms

KS = 'ks([]). ks([X|Xs]) :- k(X), ks(Xs).'


def rule(x):
    [r] = Program(x)
    return r


def propagated(x, rules='', definitions='', **kwargs):
    "The rule `x` with everything that follows from its body.  None if it is a contradiction."
    r = rule(x)
    cp = ConstraintPropagation(rules, definitions=definitions)
    chart = cp(r.body, terms=r.head.args, **kwargs)
    return None if chart is None else Rule(cp.subst(r.head), *chart)


def check(x, want, rules='', definitions='', **kwargs):
    have = propagated(x, rules, definitions, **kwargs)
    if want is None:
        assert have is None, have
    else:
        assert have is not None
        Program([have]).assert_equal(want)


#_______________________________________________________________________________
# The engine

def test_definitions_take_terms_apart():
    check('h(X,Xs) :- ks([X|Xs]).', 'h(X,Xs) :- ks([X|Xs]), k(X), ks(Xs), ks([]).', definitions=KS)


def test_definitions_build():
    check('h([X,Y]) :- k(X), k(Y).', 'h([X,Y]) :- k(X), k(Y), ks([]), ks([Y]), ks([X,Y]).', definitions=KS)
    # `Y` could be anything
    check('h([X,Y]) :- k(X).', 'h([X,Y]) :- k(X), ks([]).', definitions=KS)


def test_only_terms_that_occur():
    "The list [X|Xs] does not occur, so we do not talk about it.  Otherwise this would run forever."
    check('h(X,Xs) :- k(X), ks(Xs).', 'h(X,Xs) :- k(X), ks(Xs), ks([]).', definitions=KS)
    # a rule with a compound conclusion is just as harmless
    check('h(X,Xs) :- k(X), ks(Xs).', 'h(X,Xs) :- k(X), ks(Xs).', rules='ks([X|Xs]) :- k(X), ks(Xs).')
    check('h([X|Xs]) :- k(X), ks(Xs).', 'h([X|Xs]) :- k(X), ks(Xs), ks([X|Xs]).', rules='ks([X|Xs]) :- k(X), ks(Xs).')


def test_definitions_are_closed():
    check('h :- ks(0).', None, definitions=KS)
    check('h(X) :- ks([X|0]).', None, definitions=KS)
    check('h(X) :- ks(X).', 'h(X) :- ks(X), ks([]).', definitions=KS)

    # a one-way rule leaves it open
    check('h :- ks(0).', 'h :- ks(0).', rules='k(X) :- ks([X|Xs]).  ks(Xs) :- ks([X|Xs]).')

    # no number is even and odd
    parity = 'ev(z). ev(s(X)) :- od(X). od(s(X)) :- ev(X).'
    check('h(X) :- ev(s(s(X))), od(X).', None, rules='$fail :- ev(X), od(X).', definitions=parity)
    check('h(X) :- od(z).', None, definitions=parity)


def test_not_instantiated_enough():
    "We cannot tell yet which case it is."
    check('h(X) :- p(f(X)).', 'h(X) :- p(f(X)), p(f(a)).', definitions='p(f(a)). p(f(b)) :- q(0).')
    check('h(X) :- p(f(X)), X = b.', 'h(b) :- p(f(b)), q(0), p(f(a)).', definitions='p(f(a)). p(f(b)) :- q(0).')
    check('h(X) :- p(f(X)), X = c.', None, definitions='p(f(a)). p(f(b)) :- q(0).')


def test_trees_and_mutual_recursion():
    check('h(node(X,L,node(Y,R,leaf))) :- k(X), k(Y), tree(L), tree(R).', '''
    h(node(X,L,node(Y,R,leaf))) :- k(X), k(Y), tree(L), tree(R), tree(leaf),
        tree(node(Y,R,leaf)), tree(node(X,L,node(Y,R,leaf))).
    ''', definitions='tree(leaf). tree(node(X,L,R)) :- k(X), tree(L), tree(R).')


def test_equations():
    fundep = 'Y=Y1 :- e(X,Y), e(X,Y1).'
    check('h(A,B) :- e(X,A), e(X,B).', 'h(A,A) :- e(X,A).', rules=fundep)
    # compound terms are equal if their arguments are
    check('h(A,B) :- e(X,f(A)), e(X,f(B)).', 'h(A,A) :- e(X,f(A)).', rules=fundep)
    check('h(A,B) :- e(X,f(A)), e(X,g(B)).', None, rules=fundep)
    check('h(X) :- f(X,Y) = f(1,Z), k(X).', 'h(1) :- k(1).')
    # an equation can make other rules match
    check('h(X,Y) :- X = Y, X < Y.', None, rules='$fail :- (I < I).')
    check('h(Xs,X) :- Xs = [X], ks(Xs).', 'h([X],X) :- ks([X]), k(X), ks([]).', definitions=KS)
    # one equation leads to the next
    check('h(A,B) :- e(X,A), e(X,B), e(A,U), e(B,f(V)), k(U).', 'h(A,A) :- e(X,A), e(A,f(V)), k(f(V)).', rules=fundep)


def test_occurs_check():
    check('h(X) :- X = f(X).', None)
    check('h(X,Y) :- X = f(Y), Y = f(X).', None)
    check('h(X) :- e(Z,X), e(Z,[0|X]).', None, rules='Y=Y1 :- e(X,Y), e(X,Y1).')


def test_keep():
    "When two variables are equal, we can choose which one stays."
    for x in ['h(X,Y) :- X = Y.', 'h(X,Y) :- Y = X.']:
        r = rule(x)
        for v in r.head.args:
            cp = ConstraintPropagation()
            cp(r.body, keep=[v])
            assert cp.subst(r.head) == Term('h', v, v)


def test_builtins():
    check('h(X) :- X is 3 + 1.', 'h(4) :- (4 is 3 + 1).')
    check('h(X) :- X is 3 + 1, k(X).', None, rules='$fail :- k(4).')
    check('h :- 1 < 0.', None)
    check('h(X,Y) :- X is Y + 1.', 'h(X,Y) :- X is Y + 1.')      # not ready
    check('h(X) :- X < 0, 0 < 1.', 'h(X) :- X < 0, 0 < 1, X < 1.', rules='(I < K) :- (I < J), (J < K).')
    # in definitions
    small = 'small([X]) :- X < 3.'
    check('h([X]) :- X = 1.', 'h([1]) :- small([1]), (1 < 3).', definitions=small)
    check('h(X) :- small([X]), X = 5.', None, definitions=small)


def test_a_false_guard_is_not_a_contradiction():
    "`small(f(5))` is false, but nobody said that it is true."
    small = 'small(f(X)) :- X < 3.'
    check('h(f(5)).', 'h(f(5)).', definitions=small)
    check('h(f(1)).', 'h(f(1)) :- small(f(1)), (1 < 3).', definitions=small)
    check('h :- small(f(5)).', None, definitions=small)
    check('h(f(5)) :- a(5).', 'h(f(5)) :- a(5).', definitions='odd(f(X)) :- a(X), X != 5.')
    assert Rewrites('', definitions=small)(rule('h(f(5)).')) is not None


def test_what_the_result_says():
    cp = ConstraintPropagation('', definitions=KS)
    r = rule('h([X]) :- k(X), Y = X, (1 < 2).')
    chart = cp(r.body, terms=r.head.args)
    assert len(cp.built) == 2 and cp.built == {x for x in chart if x.fn == 'ks'}
    assert cp.checked == {Term('<', 1, 2)}
    assert cp.built <= chart
    assert len(cp.bindings) == 1

    # A given constraint is not `built`, even if we could.
    r = rule('h([X]) :- k(X), ks([X]).')
    chart = cp(r.body, terms=r.head.args)
    assert set(r.body) <= chart and not cp.built & set(r.body)

    # That is also true if they only become equal later.  Here, ks([A]) is built first, and then it implies A=B.
    [list_a, list_b] = rule('h([A],[B]).').head.args
    [A], [B] = term_vars(list_a), term_vars(list_b)
    cp2 = ConstraintPropagation('X=Y :- ks(Xs), u(Xs,X,Y).', definitions=KS)
    chart2 = cp2([Term('k', A), Term('ks', list_b), Term('u', list_a, A, B)])
    assert cp2.subst(A) == cp2.subst(B) and Term('ks', cp2.subst(list_a)) in chart2 - cp2.built

    # The object can be used again after a contradiction
    assert cp(rule('h :- ks(0).').body) is None and cp.chart is None
    assert cp(rule('h :- k(0).').body) == {Term('k', 0)} | {x for x in chart if x.fn == 'ks' and not term_vars(x)}


@pytest.mark.parametrize('definitions', [
    'ks([X|Xs]) :- k(X). ks([0|Xs]).',            # two cases for [0|Xs]
    'k(X). k(0).',
    'p(f(X)) :- e(X,Y).',                         # a local variable
    'p(f(X)) += 2.0 * q(X).',                     # not a constraint
    'p(X) :- f(X).  p(Y) :- g(Y).',
    'p(f(X)) :- p(f(f(X))).',                     # never ends
])
def test_bad_definitions(definitions):
    with pytest.raises(ValueError):
        Definitions(definitions)


#_______________________________________________________________________________
# The check that local propagation misses nothing

def overlaps(rules, definitions):
    return ConstraintPropagation(rules, definitions=definitions).overlaps()


@pytest.mark.parametrize('rules, definitions', [
    ('', KS),
    ('k(s). n(0). $fail :- k(X), n(X). (I < K) :- (I < J), (J < K). $fail :- (I < I).', KS),
    ('Y=Y1 :- e(X,Y), e(X,Y1).', KS),
    ('$fail :- ev(X), od(X).', 'ev(z). ev(s(X)) :- od(X). od(s(X)) :- ev(X).'),
    ('ws(X) :- nws(X).', 'ws([]). ws([X|Xs]) :- w(X), ws(Xs). nws([X|Xs]) :- w(X), ws(Xs).'),
    # a one-way rule that only takes terms apart
    ('k(X) :- ks([X|Xs]).', ''),
])
def test_certified(rules, definitions):
    assert overlaps(rules, definitions) == ([], [])


def test_missing_rule():
    rules = 'n(X) :- ks(X).'
    definitions = KS + 'n([]). n([X|Xs]) :- z(X).'
    missing, unknown = overlaps(rules, definitions)
    assert not unknown
    Program(missing).assert_equal('z(X) :- k(X), ks(Xs).')

    # It is a real loss.  We only find z(X) if the list occurs.
    fact = lambda chart: any(x.fn == 'z' for x in chart)
    cp = ConstraintPropagation(rules, definitions=definitions)
    X, Xs = Var('X'), Var('Xs')
    body = [Term('k', X), Term('ks', Xs)]
    assert not fact(cp(body))
    assert fact(propagated('h([X|Xs]) :- k(X), ks(Xs).', rules, definitions).body)

    # With the missing rule, nothing is lost.
    fixed = Program(rules) + Program(missing)
    assert overlaps(fixed, definitions) == ([], [])
    assert fact(ConstraintPropagation(fixed, definitions=definitions)(body))


def test_missing_contradiction_and_equation():
    missing, _ = overlaps('$fail :- p(X), q(X).', 'p(f(X)) :- a(X). q(f(X)) :- b(X).')
    Program(missing).assert_equal('$fail :- a(X), b(X).')

    missing, _ = overlaps('X=Y :- e(X,Z), p(Z), e(Y,Z).', 'p(f(X)) :- a(X).')
    assert missing == []           # nobody can build e(X,f(Z))

    missing, _ = overlaps('X=0 :- p(X).', 'p(0). p(f(X)) :- a(X).')
    [r] = missing                  # there is no f(X) for which p is true
    assert r.body[0].fn == 'a'


@pytest.mark.parametrize('rules, definitions', [
    ('ks([X|Xs]) :- k(X), ks(Xs).', ''),           # the converse of a definition, by itself
    ('a(X) :- (X is Y + 1), b(X), b(Y).', ''),
    ('', 'e(f(X),f(Y)) :- e(X,Y).'),               # two arguments
    ('', 'p(f(g(X))) :- a(X).'),                   # nested
    ('', 'small(f(X)) :- (X < 3).'),               # a builtin
    ('p(X,Y) :- q(X).', ''),                       # a local variable in the head
])
def test_unknown(rules, definitions):
    _, unknown = overlaps(rules, definitions)
    assert len(unknown) == 1


#_______________________________________________________________________________
# Simple types

def same(R, r, s):
    if isinstance(r, str): r = rule(r)
    if isinstance(s, str): s = rule(s)
    assert R.covers(r, s) and R.covers(s, r), [r, s]


def test_covers():
    R = Rewrites('k(s).', definitions=KS)
    same(R, 'h([X|Xs]) :- ks([X|Xs]).', 'h([X|Xs]) :- k(X), ks(Xs).')
    assert R.covers(rule('h(Xs) :- ks(Xs).'), rule('h([X,Y]) :- k(X), k(Y).'))
    assert R.covers(rule('h(Xs) :- ks(Xs).'), rule('h([X,s]) :- k(X).'))
    assert not R.covers(rule('h(Xs) :- ks(Xs).'), rule('h([X,Y]) :- k(X).'))
    assert not R.covers(rule('h([X|Xs]) :- ks(Xs).'), rule('h(Xs) :- ks(Xs).'))
    # the constraint is about a term that is not in the head
    same(R, 'h(X,Xs) :- ks([X|Xs]).', 'h(X,Xs) :- k(X), ks(Xs).')
    # the second one is empty
    assert R.covers(rule('h(X) :- k(X).'), rule('h(X) :- ks(0).'))


def test_free_variables():
    "`$free(X)` says that nothing else mentions X."
    R = Rewrites()
    free = rule('h(X,Y) :- $free(Y).')
    assert not R.covers(free, rule('h(s(X),X) :- $free(X).'))
    assert not R.covers(free, rule('h(X,X) :- $free(X).'))
    assert not R.covers(free, rule('h(X,Y) :- a(Y).'))
    assert R.covers(free, rule('h(s(X),Y) :- $free(Y).'))


def test_merge():
    R = Rewrites('k(s).', definitions=KS)
    same(R, R.anti_unifier(rule('h([X]) :- k(X).'), rule('h([X,Y]) :- k(X), k(Y).')), 'h([X|Xs]) :- k(X), ks(Xs).')
    same(R, R.anti_unifier(rule('h([]).'), rule('h([X]) :- k(X).')), 'h(Xs) :- ks(Xs).')
    same(R, R.anti_unifier(rule('h([]).'), rule('h([X]).')), 'h(Xs).')
    # the same pair of terms gets the same variable
    same(R, R.anti_unifier(rule('h([],[]).'), rule('h([X],[X]) :- k(X).')), 'h(Xs,Xs) :- ks(Xs).')


def test_merge_when_the_types_have_no_constraint_in_common():
    "Both sides know `ks` of their list, but neither can say it about the merged list until it is taken apart."
    R = Rewrites('', definitions=KS)
    r, s = rule('h(X,Xs) :- ks([X|Xs]).'), rule('h(X,Xs) :- k(X), ks(Xs).')
    same(R, R.anti_unifier(r, s), s)


def test_merge_keeps_constraints_on_compound_terms():
    R = Rewrites()
    same(R, R.anti_unifier(rule('h(X) :- p(f(X)), a(X).'), rule('h(X) :- p(f(X)), b(X).')), 'h(X) :- p(f(X)).')
    same(R, R.anti_unifier(rule('h(g(X)) :- p(f(g(X))).'), rule('h(0) :- p(f(0)).')), 'h(X) :- p(f(X)).')


def test_disjoin_does_not_depend_on_the_order():
    R = Rewrites('k(s).', definitions=KS)
    types = ['h([]).', 'h([X]) :- k(X).', 'h([X|Xs]) :- k(X), ks(Xs).', 'h([X,Y]) :- k(X), k(Y).', 'g(0).']
    rng = random.Random(0)
    for _ in range(10):
        rng.shuffle(types)
        have = R.disjoin(Program('\n'.join(types)))
        assert len(have) == 3
        for want in ['h([]).', 'h([X|Xs]) :- k(X), ks(Xs).', 'g(0).']:
            assert any(R.same(x, rule(want)) for x in have)


def test_truncate_term():
    [x] = rule('h(f(g(X),g(X),a,Y,3)).').head.args
    cut = {}
    y = truncate_term(x, 1, cut, constants={Term('a')})
    assert y.args[0] == y.args[1]                          # equal subterms, equal variables
    assert y.args[2] == Term('a') and y.args[3] == x.args[3]
    assert set(cut) == {x.args[0], 3}
    assert Subst({v: t for t, v in cut.items()})(y) == x


#_______________________________________________________________________________
# Type analysis

def analyze(program, inputs, outputs, types, declare, **kwargs):
    return Program(program, inputs, outputs).type_analysis(Program(types, declare, ''), use_insts=False, **kwargs)


def test_functional_dependency_on_compound_terms():
    "We used to say that `goal` is impossible, because f(A) and f(B) are not the same term.  But A=B is a solution."
    analyze('goal(A,B) += edge(X,f(A)) * edge(X,f(B)).', 'edge(_,_).', 'goal(_,_).',
            'edge(X,Y) :- e(X,Y).', 'e(_,_).', rewrites='Y=Y1 :- e(X,Y), e(X,Y1).').assert_equal('''
    edge(X,Y) :- e(X,Y).
    goal(A,A).
    ''')


def test_truncation_keeps_what_we_know():
    "This is the example from the dissertation that needed help from the user."
    analyze('bitstring([]). bitstring([0|Xs]) :- bitstring(Xs). bitstring([1|Xs]) :- bitstring(Xs).',
            '', 'bitstring(_).', '', 'bs(_).', max_depth=1,
            rewrites='b(0). b(1).', definitions='bs([]). bs([X|Xs]) :- b(X), bs(Xs).').assert_equal('''
    bitstring(Xs) :- bs(Xs).
    ''')


@pytest.mark.timeout(30)
def test_constraints_cannot_grow_forever():
    m = analyze('h(X) :- i(X). h(X) :- h(f(X)).', 'i(_).', 'h(_).', 'i(X) :- a(X).', 'a(_).', rewrites='', max_depth=1)
    m.assert_equal('i(X) :- a(X). h(X).')


def test_shift_reduce():
    m = analyze('''
    conf([],0).
    conf([X|S],K) :- conf(S,I), rule1(X,W), word(W,I,K).
    conf([X|S],K) :- conf([Z,Y|S],K), rule2(X,Y,Z).
    ''', 'word(_,_,_). rule1(_,_). rule2(_,_,_).', 'conf(_,_).', '''
    word(W,I,K) :- w(W), n(I), n(K), (I < K).
    rule1(X,W) :- k(X), w(W).
    rule2(X,Y,Z) :- k(X), k(Y), k(Z).
    ''', 'k(_). w(_). n(_). ks(_). (_ < _).', max_depth=1, rewrites='''
    n(0). (I < K) :- (I < J), (J < K). $fail :- (I < I).
    ''', definitions=KS)
    Program([r for r in m.chart if r.head.fn == 'conf']).assert_equal('''
    conf([],0).
    conf(Xs,K) :- ks(Xs), n(K), (0 < K).
    ''')


def test_impossible_by_parity():
    m = analyze('''
    even(z). even(s(X)) :- odd(X). odd(s(X)) :- even(X). goal :- even(X), odd(X).
    ''', '', 'goal.', '', 'ev(_). od(_).', max_depth=1,
        rewrites='$fail :- ev(X), od(X).', definitions='ev(z). ev(s(X)) :- od(X). od(s(X)) :- ev(X).')
    assert not any(r.head.fn == 'goal' for r in m.chart), m
    assert any(r.head.fn == 'odd' for r in m.chart)


def test_definitions_with_ready_made_rewrites():
    with pytest.raises(ValueError):
        analyze('goal :- a(X).', 'a(_).', 'goal.', 'a(X) :- k(X).', 'k(_).', rewrites=Rewrites(), definitions=KS)


def test_result_does_not_depend_on_hashing():
    code = '''
from dyna import Program
m = Program("""
conf([],0).
conf([X|S],K) :- conf(S,I), rule1(X,W), word(W,I,K).
conf([X|S],K) :- conf([Z,Y|S],K), rule2(X,Y,Z).
""", 'word(_,_,_). rule1(_,_). rule2(_,_,_).', 'conf(_,_).').type_analysis(Program("""
word(W,I,K) :- w(W), n(I), n(K). rule1(X,W) :- k(X), w(W). rule2(X,Y,Z) :- k(X), k(Y), k(Z).
""", 'k(_). w(_). n(_). ks(_).', ''), rewrites='n(0).', definitions='ks([]). ks([X|Xs]) :- k(X), ks(Xs).', max_depth=2, use_insts=False)
m.assert_equal("""
word(W,I,K) :- w(W), n(I), n(K). rule1(X,W) :- k(X), w(W). rule2(X,Y,Z) :- k(X), k(Y), k(Z).
conf([],0).
conf([X|Xs],K) :- k(X), ks(Xs), n(K).
""")
'''
    for seed in '12':
        subprocess.run([sys.executable, '-c', code], check=True, env={**os.environ, 'PYTHONHASHSEED': seed})


#_______________________________________________________________________________
# Random tests.  The reference tries every rule on every term of a larger set, over and over.

RECURSIVE = ['p', 'q', 'r']
FLAT = [('a', 1), ('b', 1), ('e', 2)]
RELATIONS = [(p, 1) for p in RECURSIVE] + FLAT
CONSTRUCTORS = [('f', 1), ('g', 2)]
CONSTANTS = [Term('z'), 0]


def random_theory(rng):
    definitions = []
    for p in RECURSIVE:
        for k in CONSTANTS:
            if rng.random() < .5: definitions.append(Rule(Term(p, k), *([FAIL] if rng.random() < .1 else [])))
        for f, n in CONSTRUCTORS:
            if rng.random() < .6:
                xs = [Var(f'X{i}') for i in range(n)]
                definitions.append(Rule(Term(p, Term(f, *xs)), *(Term(rng.choice(RECURSIVE + ['a', 'b']), x) for x in xs)))
    rules = []
    vs = [Var('X'), Var('Y')]
    for _ in range(rng.randint(0, 2)):
        body = [Term(p, *(rng.choice(vs) for _ in range(n))) for p, n in rng.choices(RELATIONS, k=2)]
        bound = sorted(term_vars(tuple(body)))
        if rng.random() < .2:
            head = FAIL
        elif rng.random() < .2 and len(bound) == 2:
            head = Term('=', *bound)
        else:
            p, n = rng.choice(RELATIONS)
            head = Term(p, *(rng.choice(bound) for _ in range(n)))
        rules.append(Rule(head, *body))
    return Program(rules), Program(definitions)


def random_term(rng, vs, depth):
    if depth == 0 or rng.random() < .5: return rng.choice(vs)
    f, n = rng.choice(CONSTRUCTORS)
    return Term(f, *(random_term(rng, vs, depth-1) for _ in range(n)))


def random_body(rng, vs, depth=1):
    return [Term(p, *(random_term(rng, vs, depth) for _ in range(n))) for p, n in rng.choices(RELATIONS, k=rng.randint(1, 3))]


@pytest.mark.parametrize('seed', range(4))
def test_random_builtins(seed):
    "Every solution of the constraints is a solution of the result.  We try all small values for the variables."
    rng = random.Random(seed)
    vs = [Var('X'), Var('Y')]
    ops = {'<': lambda x, y: x < y, '<=': lambda x, y: x <= y, '!=': lambda x, y: x != y}
    numbers = range(4)

    def comparison(xs): return Term(rng.choice([*ops]), *rng.sample([*xs, *rng.sample(numbers, 2)], 2))

    contradictions = solutions = 0
    for _ in range(150):
        U, V = Var('U'), Var('V')
        definitions = [Rule(Term(p, Term('f', U, V)), *rng.sample([Term('a', U), Term('a', V), Term('b', U)], rng.randint(0, 1)),
                            *(comparison([U, V]) for _ in range(rng.randint(0, 2)))) for p in 'pq']
        definitions += [Rule(Term('p', n)) for n in numbers if rng.random() < .3]
        truth = {(p, n) for p in 'ab' for n in numbers if rng.random() < .7}

        def true(x):
            "What a ground constraint means."
            if x.fn in ops: return ops[x.fn](*x.args)
            if x.fn in 'ab': return (x.fn, x.args[0]) in truth
            for d in definitions:
                s = Subst().cover(d.head, x)
                if s is not Subst.FAIL: return all(map(true, s(d.body)))
            return False

        def value(): return rng.choice([*vs, *numbers])
        body = [Term(rng.choice('pq'), Term('f', value(), value())) if rng.random() < .4 else Term(rng.choice('ab'), value())
                for _ in range(rng.randint(0, 3))] + [comparison(vs) for _ in range(rng.randint(0, 1))]
        cp = ConstraintPropagation('', definitions=Program(definitions))
        chart = cp(body, terms=[Term('f', value(), value()) for _ in range(rng.randint(0, 2))])
        contradictions += chart is None
        for xs in product(numbers, repeat=2):
            s = Subst(dict(zip(vs, xs)))
            if not all(map(true, s(tuple(body)))): continue
            solutions += 1
            assert chart is not None, [definitions, body, s]
            assert all(map(true, s(tuple(chart)))), [definitions, body, chart, s]
    assert contradictions > 5 and solutions > 100


def larger(terms, limit=14):
    "Add terms that are made from `terms`."
    terms = [*terms, *(k for k in CONSTANTS if k not in terms)]
    for f, n in CONSTRUCTORS:
        for xs in product(list(terms), repeat=n):
            if len(terms) >= limit: break
            if Term(f, *xs) not in terms: terms.append(Term(f, *xs))
    return terms


def reference(rules, definitions, body, terms):
    "Everything that follows, by brute force.  Returns the facts and the substitution, or None."
    subst = Subst()
    facts = set(body)
    while True:
        for x in [x for x in facts if x.fn == '=']:
            subst = subst.mgu(*x.args)
            if subst is Subst.FAIL or any(v in term_vars(subst(t)) for v, t in subst.items()): return
        facts = {subst(x) for x in facts if x.fn != '='}
        if FAIL in facts: return
        everything = {u for t in [*terms, *(a for x in facts for a in x.args)] for u in subterms(subst(t))}
        new = set()
        for d in definitions:
            for t in everything:
                s = Subst().cover(d.head, Term(d.head.fn, t))
                if s is Subst.FAIL: continue
                if s(d.head) in facts: new.update(s(d.body))
                if facts.issuperset(s(d.body)): new.add(s(d.head))
        for x in facts:
            if any(x.signature == d.head.signature for d in definitions) and not isinstance(x.args[0], Var):
                if all(Subst().cover(d.head, x) is Subst.FAIL for d in definitions): return     # all cases are flat
        for r in rules:
            matches = [Subst()]
            for b in r.body:
                matches = [s1 for s in matches for x in facts for s1 in [s.copy().cover(b, x)] if s1 is not Subst.FAIL]
            new.update(s(r.head) for s in matches)
        new = {x for x in new if not (x.fn == '=' and x.args[0] == x.args[1])}
        new = {x for x in new if x.fn == '=' or all(a in everything for a in x.args)}
        if new <= facts: return facts, subst
        facts |= new


@pytest.mark.parametrize('seed', range(4))
def test_random_propagation(seed):
    rng = random.Random(seed)
    vs = [Var('X'), Var('Y'), Var('Z')]
    certified = lost = 0
    for _ in range(150):
        rules, definitions = random_theory(rng)
        cp = ConstraintPropagation(rules, definitions=definitions)
        missing, unknown = cp.overlaps()
        assert not unknown
        for _ in range(3):
            body = random_body(rng, vs)
            chart = cp(body)
            want = reference(rules, definitions, body, larger({u for x in body for a in x.args for u in subterms(a)}))

            if chart is None:                          # sound
                assert want is None
                continue
            if want is None:                           # complete, if the check says so
                assert missing
                lost += 1
                continue
            facts, subst = want

            # The two solutions of the equations may name variables differently.
            rename = Subst().cover(Term('$', *map(cp.subst, vs)), Term('$', *map(subst, vs)))
            assert rename is not Subst.FAIL
            have = {rename(x) for x in chart}
            assert have <= facts
            terms = {rename(t) for t in cp.terms}
            if have == {x for x in facts if terms.issuperset(x.args)}:
                certified += not missing
            else:
                assert missing
                lost += 1
    assert certified > 50 and lost > 0                 # the test is not vacuous


@pytest.mark.parametrize('seed', range(4))
def test_random_types(seed):
    "`anti_unifier` gives the least upper bound, and truncation is an upper bound that knows as much as possible."
    rng = random.Random(100 + seed)
    vs = [Var('X'), Var('Y')]
    bounds = 0

    def random_type(depth):
        return Rule(Term('h', random_term(rng, vs, depth), random_term(rng, vs, depth)), *random_body(rng, vs))

    for _ in range(80):
        rules, definitions = random_theory(rng)
        R = Rewrites(rules, definitions)
        if R.cp.overlaps() != ([], []): continue
        r, s = random_type(2), random_type(2)
        if R(r) is None or R(s) is None: continue

        t = R.anti_unifier(r, s)
        assert R.covers(t, r) and R.covers(t, s)
        assert term_vars(t.body) <= term_vars(t.head)

        # Every other type that covers both.  We put everything that is true of both into one type for each head.
        U, V = Var('U'), Var('V')
        for head in [Term('h', U, V), Term('h', U, U), Term('h', Term('f', U), V), Term('h', Term('g', U, V), Var('W'))]:
            if not (R.covers(Rule(head), r) and R.covers(Rule(head), s)): continue
            xs = [U, V, Term('f', U), Term('g', U, U), Term('g', V, U)]
            true = [x for p, n in RELATIONS for args in product(xs, repeat=n) for x in [Term(p, *args)]
                    if term_vars(x) <= term_vars(head) and R.covers(Rule(head, x), r) and R.covers(Rule(head, x), s)]
            bounds += len(true)
            assert R.covers(Rule(head, *true), t), [Rule(head, *true), t]
    assert bounds > 0
