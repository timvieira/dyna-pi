"""
Abbreviation when types have free variables, as in swap(A,B,B,A) with A and B free.

A type with free variables describes facts that hold for all values, and different variables are different: the facts
p(X,Y) and p(X,X) have different types, even though p(0,0) is an instance of both.  Each derived fact must go to
one type; otherwise it is counted twice.
"""
from itertools import product

from dyna import Program, Rule, Term, Var, Subst, fresh, term_vars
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


# ---- `covers` and `disjoint` against the definition

def has_type(t, item):
    """Does the item, a term with variables, have the simple type `t`?

    `$bound(X)`: X is ground.  `$free(X)`: X is a variable, and it is in no other argument."""
    value = Subst().cover(t.head, item)
    if value is Subst.FAIL: return False
    for c in t.body:
        [X] = c.args
        others = [value(Y) for Y in term_vars(t.head) if Y is not X]
        if c.fn == '$bound' and term_vars(value(X)): return False
        if c.fn == '$free' and (not isinstance(value(X), Var) or value(X) in term_vars(others)): return False
    return True


def test_covers_and_disjoint_mean_what_they_say():
    X, Y, V, W = map(Var, 'XYVW')
    def s(x): return Term('s', x)
    ts = []
    for args in [(X, Y), (X, X), (1, Y), (s(X), Y), (X, s(X)), (s(X), X), (s(X), s(Y)), (1, 1)]:
        head = Term('f', *args)
        for modes in product([None, '$free', '$bound'], repeat=len(term_vars(head))):
            ts.append(fresh(Rule(head, *(Term(m, v) for m, v in zip(modes, term_vars(head)) if m))))
    terms = [1, 2, s(1), s(2), V, W, s(V), s(W)]
    items = [Term('f', a, b) for a, b in product(terms, terms)]
    has = [{x for x in items if has_type(t, x)} for t in ts]
    R = Rewrites('')
    for (a, A), (b, B) in product(zip(ts, has), repeat=2):
        if R.covers(a, fresh(b)): assert B <= A, [a, b]
        if R.disjoint(a, b):      assert not A & B, [a, b]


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
