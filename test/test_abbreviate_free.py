"""
Abbreviation when types have free variables, as in swap(A,B,B,A) with A and B free.

A type with free variables describes facts that hold for all values, and different variables are different: the facts
p(X,Y) and p(X,X) have different types, even though p(0,0) is an instance of both.  Each derived fact must go to
one type; otherwise it is counted twice.
"""
from itertools import product

from dyna import Program, Rule, Term, Var
from dyna.analyze.rewrites import Rewrites


def types(arity):
    "All types p(...) of this arity whose arguments are free or bound variables, possibly repeated."
    seen = set()
    for xs in product(range(arity), repeat=arity):
        names = {}
        xs = tuple(names.setdefault(x, len(names)) for x in xs)
        if xs not in seen:
            seen.add(xs)
            for kinds in product(['$free', '$bound'], repeat=len(names)):
                yield xs, kinds


def simple_type(xs, kinds):
    V = [Var(f'V{i}') for i in range(len(kinds))]
    return Rule(Term('p', *[V[x] for x in xs]), *[Term(k, v) for k, v in zip(kinds, V)])


def meets(s, t):
    "Can one fact have both types?  Only if their free variables match one to one."
    (xs, ks), (ys, kt) = s, t
    return (all(ks[x] == kt[y] for x, y in zip(xs, ys))
            and all((x == x1) == (y == y1)
                    for x, y in zip(xs, ys) for x1, y1 in zip(xs, ys)
                    if ks[x] == ks[x1] == '$free'))


def test_disjoint_does_not_depend_on_argument_order():
    R = Rewrites('')
    for arity in [1, 2, 3]:
        for s, t in product(list(types(arity)), repeat=2):
            assert R.disjoint(simple_type(*s), simple_type(*t)) == (not meets(s, t)), [s, t]


def test_covers_distinguishes_free_variables():
    R = Rewrites('')
    xy, xx = simple_type((0, 1), ['$free'] * 2), simple_type((0, 0), ['$free'])
    assert not R.covers(xy, xx)
    assert not R.covers(xx, xy)


def check(src, data, want):
    p = Program(src)
    q = p.abbreviate()
    assert len(q) > 0
    (p + Program(data)).solve().user_query('goal').assert_equal(f'goal += {want}.')
    (q + Program(data)).solve().user_query('goal').assert_equal(f'goal += {want}.')


def test_each_fact_goes_to_one_type():
    # 1 + 0.5 + 0.25 + ... = 2
    check("""
    swap(A,B,B,A) += 1.
    swap(A,B,C,D) += swap(B,A,C,D) * c.
    goal += swap(A,B,C,D) * u(A) * u(B) * u(C) * u(D).
    inputs: c; u(_).
    outputs: goal.
    """, 'c += 0.5. u(0) += 1.', 2)


def test_body_makes_two_free_variables_equal():
    # the second rule derives p(A,A), which is not an instance of the type of p(A,B)
    check("""
    p(A,B) += 1.
    p(B,A) += q(A,B,B) * c.
    q(A,A,A) += 1.
    goal += p(B,B) * u(B).
    inputs: c; u(_).
    outputs: goal.
    """, 'c += 0.5. u(0) += 1.', 1.5)
