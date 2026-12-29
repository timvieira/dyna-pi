"""`abbreviate` drops the free arguments of a relation.  That is right only if the value is the same for each of them."""
import pytest
from dyna import Program, Rule, Term
from dyna.analyze.rewrites import Rewrites


HEAD = 'inputs: w(_); e(_,_). outputs: goal. '
INF = float('inf')
DATA = 'w(1) += 2. w(2) += 3. e(1,1) += 5. e(1,2) += 7.'


def program(src): return Program(HEAD + src)


def total(answer):
    "The value of the only item in `answer`."
    [r] = answer
    [v] = r.body
    return v


@pytest.mark.parametrize('src, want', [
    # `a` gives Y a value, although only a part of the argument of `w`
    ('goal += p(X) * e(1,X).  p(Y) += a(Y) * i(Y).  a(Y) += w(g(Y)).  a(Y) += w(Y).  i(Z).', 2*5 + 3*7),
    ('goal += h(1).  h(X) += f(X,Y).  f(X,Y) += w(1).', INF),                        # Y is summed, X is not
    ('goal += h(1).  h(X) += f(X,Y) * w(Y).  f(X,Y) += w(1).', 10),
])
def test_values(src, want):
    p = program(src)
    for q in (p, p.abbreviate()):
        assert total(q.solver2()(DATA).user_query('goal')) == want


def test_abbreviate_an_input_with_a_free_argument():
    "`w(X,1)` has the same value for every X.  The new relation has that value, and not the sum of them all."
    p = Program('inputs: w(_,_); e(_). outputs: goal. goal += w(X,1) * e(X).')
    types = p.type_analysis(input_type='w(X,Y) += $free(X) * $bound(Y).  e(X) += $bound(X).  inputs: n(_).')
    data = 'w(X,1) += 2.  e(1) += 5.  e(2) += 7.'
    for q in (p, p.abbreviate(types=types)):
        assert total(q.solver2()(data).user_query('goal')) == 24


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


# ---- every relation, and not only `goal`

BOUND = 'e(X,Y) += $bound(X) * $bound(Y).  w(X) += $bound(X).  '
MORE = ' e(2,2) += 11. w(g(1)) += 13.'


@pytest.mark.parametrize('src, types, data, want', [
    # a variable that a rule sums over, and that only a free argument mentions
    ('p(X,Y) += w(1).  q(X) += w(X) * p(Y,X).', None, '', {'p(8,9)': 2, 'q(1)': INF, 'q(9)': 0}),
    ('p(X,X) += w(1).  q(X) += p(X,Y).  r(X) += p(X,Y) * w(Y).', None, '', {'p(8,9)': 0, 'p(9,9)': 2, 'q(9)': 2, 'r(2)': 6, 'r(9)': 0}),
    # one relation, with several types that overlap or do not
    ('p(X,Y) += w(X).  p(1,Y) += w(2).  p(X,2) += w(1).', None, '', {'p(1,9)': 5, 'p(1,2)': 7, 'p(2,2)': 5, 'p(8,2)': 2, 'p(8,9)': 0}),
    ('p(X,X) += 1.  p(X,Y) += w(X).  q(X,Y) += p(X,Y) * p(Y,X).', None, '', {'p(1,1)': 3, 'p(1,2)': 2, 'p(9,9)': 1, 'q(1,1)': 9, 'q(1,2)': 6, 'q(9,9)': 1}),
    # structure around a free argument
    ('p(c(X,Y)) += w(X).  q(Y) += p(c(1,Y)).  r(X) += p(X) * w(1).', None, '', {'p(c(1,9))': 2, 'p(1)': 0, 'q(9)': 2, 'r(c(2,8))': 6}),
    ('p(X) += w(g(X)).  p(Y) += w(Y) * (Y != 1).', None, '', {'p(1)': 13, 'p(2)': 3, 'p(9)': 0}),
    # recursion through a free argument
    ('p(X,Z) += w(X).  p(X,Z) += e(X,Y) * p(Y,Z).', None, 'ACYCLIC', {'p(3,9)': 0, 'p(2,9)': 3, 'p(1,9)': 2 + 7*3}),
    # an input with a free argument
    ('q(X) += i(X,1).  r(Y) += i(X,Y) * w(X).  s += i(X,2).', BOUND + 'i(X,Y) += $free(X) * $bound(Y).', ' i(X,1) += 17. i(X,2) += 19.',
     {'q(9)': 17, 'r(1)': 17 * 18, 'r(2)': 19 * 18, 's': INF}),
    ('q(X,Y) += i(X,Y).  r += i(X,Y) * w(X) * w(Y).', BOUND + 'i(X,X) += $free(X).', ' i(X,X) += 17.',
     {'q(9,9)': 17, 'q(8,9)': 0, 'r': 17 * (4 + 9 + 169)}),
    # an input with two types
    ('q(Y) += i(X,Y).  r(X) += i(X,Y).', BOUND + 'i(1,Y) += $bound(Y).  i(2,Y) += $bound(Y).', ' i(1,1) += 17. i(2,1) += 19.',
     {'q(1)': 36, 'q(2)': 0, 'r(1)': 17, 'r(2)': 19}),
    # an input with a domain that the user gives
    ('q(X) += e(X,Y) * w(Y).  r(X,Z) += w(X).', 'e(X,Y) += n(X) * n(Y).  w(X) += n(X).  inputs: n(_).', ' n(1). n(2). n(g(1)).',
     {'q(1)': 5*2 + 7*3, 'q(2)': 33, 'r(2,9)': 3, 'r(9,9)': 0}),
])
def test_every_relation(src, types, data, want):
    p = Program('inputs: w(_); e(_,_); i(_,_). outputs: p(_); p(_,_); q(_); q(_,_); r; r(_); r(_,_); s. ' + src)
    if types is None: q = p.abbreviate()
    else:             q = p.abbreviate(types=p.type_analysis(input_type=types if 'inputs' in types else types + ' inputs: unused(_).'))
    data = 'w(1) += 2. w(2) += 3. e(1,2) += 7.' if data == 'ACYCLIC' else DATA + MORE + data
    for a in (p, q):
        chart = a.solver2()(data)
        have = {x: sum(v for r in chart.user_query(x) for v in r.body) for x in want}
        assert have == want


def test_abbreviating_twice():
    p = program('goal += p(X,Y) * w(X).  p(X,Z) += q(X,Y) * e(1,Z).  q(X,X) += w(1).  q(X,Y) += w(X) * (Y = 1).')
    for q in (p, p.abbreviate(), p.abbreviate().abbreviate()):
        assert total(q.solver2()(DATA).user_query('goal')) == (5 + 7) * ((2 + 2) * 2 + (2 + 3) * 3)


INPUT = 'inputs: i(_,_). outputs: q(_). q(X) += i(X,Y).'


def abbreviate(src, input_type):
    p = Program(src)
    return p.abbreviate(types=p.type_analysis(input_type=input_type + '  inputs: unused(_).'))


@pytest.mark.parametrize('input_type', [
    'i(1,Y) += $bound(Y).  i(X,Y) += $free(X) * $bound(Y).',          # `i(X,2)` has a value at X = 1, too
    'i(X,Y) += (X < 3) * $bound(Y).  i(X,Y) += (X > 1) * $bound(Y).',
])
def test_overlapping_input_types_are_refused(input_type):
    "A fact with two types would be counted twice."
    with pytest.raises(AssertionError, match='overlap'): abbreviate(INPUT, input_type)


@pytest.mark.parametrize('input_type', [
    'i(1,Y) += $bound(Y).  i(X,Y) += (X != 1) * $bound(X) * $bound(Y).',
    'i(1,Y) += $bound(Y).  i(X,Y) += (X > 1) * $bound(X) * $bound(Y).',
])
def test_constraints_can_separate_input_types(input_type):
    q = abbreviate(INPUT, input_type)
    chart = q.solver2()('i(1,1) += 2.  i(2,1) += 3.  i(3,1) += 5.  i(1,2) += 7.')
    assert [total(chart.user_query(x)) for x in ('q(1)', 'q(2)', 'q(3)')] == [9, 3, 5]


def test_types_may_overlap():
    "Each rule picks one type for the items that it derives."
    p = program('goal += p(X,Y) * w(X).  p(X,Y) += w(Y).  p(1,Y) += w(Y) * w(1).  p(X,X) += w(X).')
    q = p.abbreviate()
    assert not q.types.is_disjoint()
    both = 2 + 3
    assert total(p.solver2()(DATA).user_query('goal')) == total(q.solver2()(DATA).user_query('goal')) == \
        2*both + 3*both + 2*(both*2) + (2*2 + 3*3)


def test_a_missing_type_is_refused():
    "Without a type for `p(2)`, its derivations would be lost."
    p = program('goal += p(X).  p(1) += w(1).  p(2) += w(2).')
    types = p.type_analysis()
    types.chart = types.chart.spawn([t for t in types.chart if t.head != Term('p', 2)])
    with pytest.raises(AssertionError, match='no type covers'): p.abbreviate(types=types)


def test_equations_do_not_hide_a_free_variable():
    p = Program('inputs: w(_). outputs: p(_,_); q(_). p(Y,2) += w(1).  q(X) += p(Y,2) * (X = Y).')
    q = p.abbreviate()
    [t] = [t for t in q.types.chart if t.head.fn == 'q']
    assert [c.fn for c in t.body] == ['$free']


def test_an_argument_with_a_constraint_is_not_dropped():
    "`X` can have any value but Y.  Reading `i(X,Y)` at one X would test the constraint there."
    p = Program('inputs: i(_,_). outputs: q(_,_). q(X,Y) += i(X,Y).')
    q = p.abbreviate(types=p.type_analysis(input_type='i(X,Y) += $free(X) * $bound(Y) * (X != Y).  inputs: unused(_).'))
    [r] = [r for r in q if any(b.fn == 'i' for b in r.body)]
    assert r.same(Program(f'{r.head.fn}(X,Y) += i(X,Y) * (X != Y).').rules[0])


def test_overlapping_useful_types_are_refused():
    "`p(1,1)` has two of the types that the outputs need, and no type covers the head of the rule."
    p = Program('inputs: w(_). outputs: p(1,_); p(_,1). p(X,Y) += w(X) * w(Y).')
    with pytest.raises(AssertionError, match='overlap'): p.abbreviate(types=p.usefulness_analysis())


def test_separate_useful_types():
    p = Program('inputs: w(_). outputs: p(1,_); p(2,_). p(X,Y) += w(X) * w(Y).')
    q = p.abbreviate(types=p.usefulness_analysis())
    chart = q.solver2()(DATA)
    assert [total(chart.user_query(x)) for x in ('p(1,1)', 'p(1,2)', 'p(2,1)', 'p(2,2)')] == [4, 6, 6, 9]
