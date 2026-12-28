"""`abbreviate` drops the free arguments of a relation.  That is right only if the value is the same for each of them."""
import pytest
from dyna import Program, Rule, Term
from dyna.analyze.rewrites import Rewrites


HEAD = 'inputs: w(_); e(_,_). outputs: goal. '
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
    ('goal += h(1).  h(X) += f(X,Y).  f(X,Y) += w(1).', float('inf')),               # Y is summed, X is not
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
