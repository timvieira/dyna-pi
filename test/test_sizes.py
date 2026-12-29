import random
import re
import warnings
from collections import defaultdict
from itertools import product

import pytest
import sympy

from dyna import Boolean, Program, Rule, Subst, Term, Var, fresh, snap, term_vars, is_var
from dyna.analyze.runtime import Runtime, Symbol
from dyna.analyze.sizes import Sizes, SizeDecl, SizeError, builtin_decls
from dyna.builtin import Builtins, is_builtin
from dyna.exceptions import DynaParserException, InstFault


def body(x):
    [r] = Program(f'h += {x}.')
    return r.body


def sizes(src, head, constraints, V=''):
    "Bound the number of values for the variables of `head`, given those in `V`."
    [r] = Program(f'h({head}) += {constraints} * v({V}).' if V else f'h({head}) += {constraints}.')
    given = [b for b in r.body if b.fn == 'v']
    return Sizes(src).bound(r.head, [b for b in r.body if b.fn != 'v'], term_vars(given))


n, k, g, w = map(Symbol, 'nkgw')

#_______________________________________________________________________________
# Syntax

def test_syntax():
    s = Sizes("""
    sizes: n, k, w, g.   % the parameters can come before or after the declarations
    |times(+X, +Y, Z)| <= 1.
    |word(W, +I, K)| <= 1.  |word(W, I, +K)| <= 1.  |word(W, I, K)| <= n.
    |k(X)| <= k.
    |pos(I)| <= n + 1.
    |w(_)| <= min(w, 3*n^2).
    |even(X), prime(X)| <= 1.
    |rewrite(+X, Y), k(Y)| <= g.
    |Z is +X * +Y| <= 1.
    |stack([+X|Xs])| <= (n + 2)^2 * k.
    |+I < K, pos(K)| <= n.
    |k(X), w(X)| <= 0.
    |(+X = Y)| <= 1.
    """)
    assert s.params == ['n', 'k', 'w', 'g']
    assert len(s.decls) == 14
    assert [len(d.given) for d in s.decls] == [2, 1, 1, 0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 1]
    assert s.decls[6].bound == sympy.Min(w, 3*n**2)

    # what we print means the same
    t = Sizes(str(s))
    assert t.params == s.params
    for a, b in zip(s.decls, t.decls):
        assert a.bound == b.bound
        a, b = [Rule(Term('$d', *d.constraints, Term('$g', *sorted(d.given, key=str)))) for d in (a, b)]
        assert a.same(b)


@pytest.mark.parametrize('src, message', [
    ('|k(X)| <= k.', 'unknown size parameter `k`'),
    ('sizes: k. |k(X)| <= K.', 'lower case'),
    ('sizes: k. |k(+f(X))| <= k.', 'can only mark a variable'),
    ('sizes: k. |k(X)| <= k - 1.', 'not a size'),
    ('sizes: k. |k(X)| <= k ^ k.', 'not a size'),
    ('sizes: k. |k(X)| <= 1.5.', 'not a size'),
    ('sizes: k. |k(X)| <= -1.', 'not a size'),
    ('sizes: k. |X| <= k.', 'not a constraint'),
    ('sizes: k. |k(X)| = k.', ''),
    ('sizes: k. |k(X)| <= k', ''),
    ('sizes: k. k(X) += 1.', ''),
])
def test_syntax_errors(src, message):
    with pytest.raises(DynaParserException, match=re.escape(message)):
        Sizes(src)


def test_main_language_is_unchanged():
    with pytest.raises(DynaParserException):
        Program('|k(X)| <= k.')

#_______________________________________________________________________________
# Meaning

def test_functional_dependency():
    src = 'sizes: n. |at(W,I,K)| <= n. |at(W,+I,K)| <= 1. |pos(I)| <= n + 1.'
    assert sizes(src, 'W,I,K', 'at(W,I,K) * pos(I) * pos(K)') == n
    assert sizes(src, 'W,I,K', 'at(W,I,K)', 'I') == 1
    assert sizes(src, 'W,I,K', 'at(W,I,K)', 'K') == n
    assert sizes(src, 'I,K', 'pos(I) * pos(K)') == (n + 1)**2
    assert sizes(src, 'I,J,K', 'at(W,I,J) * at(W2,J,K)') == n        # one step gives J, the next K


def test_instances_only():
    "A declaration about some instances of a constraint does not bound the others."
    src = 'sizes: g. |rewrite(X,Y)| <= g. |rewrite("ROOT",Y)| <= 1. |rewrite(X,X)| <= 2.'
    assert sizes(src, 'X,Y', 'rewrite(X,Y)') == g
    assert sizes(src, 'Y', 'rewrite("ROOT",Y)') == 1
    assert sizes(src, 'X', 'rewrite(X,X)') == sympy.Min(2, g)


def test_several_constraints():
    total = 'sizes: g, k. |k(X)| <= k. |e(X,Y), k(Y)| <= g.'
    each = 'sizes: g, k. |k(X)| <= k. |e(+X,Y), k(Y)| <= g.'
    assert sizes(total, 'X,Y', 'k(X) * e(X,Y) * k(Y)').subs({k: 10, g: 3}) == 3
    assert sizes(each, 'X,Y', 'k(X) * e(X,Y) * k(Y)').subs({k: 10, g: 3}) == 30
    assert sizes(each, 'X,Y', 'k(X) * e(X,Y)') == sympy.oo


def test_nothing_and_infinity():
    src = 'sizes: k. |k(X), w(X)| <= 0. |k(X)| <= k.'
    assert sizes(src, 'X,Y', 'k(X) * w(X) * u(Y)') == 0
    assert sizes(src, 'X,Y', 'k(X) * u(Y)') == sympy.oo
    assert sizes(src, '1', 'k(X) * u(Y)') == 1         # how many heads, not how many ways to derive them


def test_implicit():
    assert sizes(None, 'X,Y', 'k(X) * n(Y) * (X < Y)') == k * n
    assert sizes(None, 'X,Y', 'k(X) * (X < Y)') == sympy.oo


#_______________________________________________________________________________
# Brute force

def solutions(constraints, facts):
    "All values for the variables of `constraints`, which have no compound arguments."
    def go(i, env):
        if i == len(constraints):
            yield env
            return
        c = constraints[i]
        for row in facts[c.signature]:
            e = dict(env)
            if all((e.setdefault(a, x) if is_var(a) else a) == x for a, x in zip(c.args, row)):
                yield from go(i + 1, e)
    return go(0, {})


def most(constraints, given, out, facts):
    "The largest number of values for `out`, over the values of `given`."
    groups = defaultdict(set)
    for e in solutions(constraints, facts):
        groups[tuple(e[v] for v in given)].add(tuple(e[v] for v in out))
    return max(map(len, groups.values()), default=0)


def random_constraint(rng, relations, vs):
    fn, arity = rng.choice(relations)
    return Term(fn, *(rng.randrange(2) if rng.random() < .15 else rng.choice(vs) for _ in range(arity)))


def random_declarations(rng, relations, facts):
    "One declaration for each relation, and three more.  All of them are true and as tight as possible."
    def declare(cs, given):
        return SizeDecl(cs, given, sympy.Integer(most(cs, given, list(term_vars(cs)), facts)))
    s = Sizes('')
    s.decls = [declare([Term(fn, *(Var('A') for _ in range(arity)))], []) for fn, arity in relations]
    for _ in range(3):
        cs = [random_constraint(rng, relations, [Var(x) for x in 'ABC']) for _ in range(rng.choice([1, 1, 2]))]
        s.decls.append(declare(cs, [v for v in term_vars(cs) if rng.random() < .5]))
    return s


def test_bounds_hold():
    "Declarations measured on random relations never give a bound that is too low, and often the exact number."
    relations = [('e', 2), ('k', 1), ('w', 1), ('t', 3)]
    exact = total = 0
    for seed in range(1500):
        rng = random.Random(seed)
        facts = {r: {tuple(rng.randrange(4) for _ in range(r[1])) for _ in range(rng.randrange(1, 9))} for r in relations}
        s = random_declarations(rng, relations, facts)
        constraints = [random_constraint(rng, relations, [Var(x) for x in 'XYZ']) for _ in range(rng.randrange(1, 4))]
        head = [v for v in term_vars(constraints) if rng.random() < .8]
        V = [v for v in head if rng.random() < .4]
        want, have = most(constraints, V, head, facts), s.bound(Term('h', *head), constraints, V)
        assert want <= have, [seed, want, have]
        exact += want == have
        total += 1
    assert exact > total / 4


@pytest.mark.parametrize('declared', [False, True])
def test_firings_stay_below_the_bound(declared):
    """Random programs with random inputs: no rule fires more often than its time bound says, and there are no more
    items than the space bound says."""
    for seed in range(150):
        rng = random.Random(seed)
        params = [('k', 1), ('n', 1), ('r', 2)]
        facts = defaultdict(set)
        for fn, arity in params:
            facts[fn, arity] = {tuple(rng.randrange(4) for _ in range(arity)) for _ in range(rng.randrange(1, 7))}

        def rule(fn, relations):
            vs = [Var(x) for x in 'XYZ']
            b = [random_constraint(rng, relations, vs) for _ in range(rng.randrange(1, 4))]
            vs = list(term_vars(b)) or [0]
            return Rule(Term(fn, rng.choice(vs), rng.choice([*vs, 0, 1])), *b)

        types = Program([rule(fn, params) for fn in ('a', 'b', 'b')], inputs=Program('k(_). n(_). r(_,_).'))
        p = Program([rule('c', [('a', 2), ('b', 2)]), rule('c', [('a', 2), ('b', 2)]),
                     rule('d', [('a', 2), ('b', 2), ('c', 2)])], inputs=Program('a(_,_). b(_,_).'))
        S = p.type_analysis(types, sizes=random_declarations(rng, params, facts) if declared else None)

        # every item that the types allow is there
        for r in [*types, *p]:
            for e in list(solutions(r.body, facts)):
                facts[r.head.signature].add(tuple(e.get(a, a) if is_var(a) else a for a in r.head.args))

        values = {Symbol(fn): len(facts[fn, arity]) for fn, arity in params}
        def value(x): return x.x.subs(values)
        for r in p:
            assert len(list(solutions(r.body, facts))) <= value(Runtime(S)(r)), [seed, r]
        assert sum(len(facts[x, 2]) for x in 'abcd') <= value(S.size()), seed

#_______________________________________________________________________________
# Builtins

VALUES = [0, 1, 2, -1, -2, 0.5, True, False, "", "a", "aa", "b"]

def answers(c, vs):
    "The values of `vs` for which the solver says that the builtin `c` holds.  None if it cannot run."
    found = set()
    try:
        for _ in Builtins(None)(c):
            found.add(tuple(snap(v) for v in vs))
    except (InstFault, TypeError):         # TypeError: 1 < "a"
        return None
    return found


@pytest.mark.parametrize('decl', [d for ds in builtin_decls().values() for d in ds], ids=str)
def test_builtin_table(decl):
    "Compare each entry with the solver, for all values of the marked variables."
    [c] = decl.constraints
    given = sorted(decl.given, key=str)
    others = [v for v in term_vars(c) if v not in decl.given]
    ran = 0
    for xs in product(VALUES, repeat=len(given)):
        s = Subst(zip(given, xs))
        # the entry has to say when it applies
        applies = decl.steps([s(c)])
        if not decl.constant: assert applies
        if not applies: continue

        # solve for the others
        r = fresh(Rule(Term('h', *others), s(c)))
        found = answers(r.body[0], r.head.args)
        if found is not None:
            assert len(found) <= decl.bound, [xs, found]
            ran += bool(found)

        # the others have values already, and the builtin only checks them
        true = {ys for ys in product(VALUES, repeat=len(others)) if answers(Subst(zip(others, ys))(s(c)), [])}
        assert len(true) <= decl.bound, [xs, true]
    assert ran, 'the solver can never use this entry'


def test_builtins():
    for src in [None, 'sizes: n. |n(X)| <= n.']:
        assert sizes(src, 'X,Y,Z', 'n(X) * n(Y) * (Z is X + Y)') == n**2
        assert sizes(src, 'X,Y', 'n(X) * (Y is X + 1)') == n
        assert sizes(src, 'X,Y', 'n(X) * (X is Y + 1)') == n
        assert sizes(src, 'X,Y', 'n(X) * (X is abs(Y))') == 2*n
        assert sizes(src, 'X,Y', 'n(X) * (Y = f(X))') == n
        assert sizes(src, 'X,Y', 'n(X) * (X = f(Y))') == n
        # zero
        assert sizes(src, 'X,Y', 'n(X) * (X is 2 * Y)') == n
        assert sizes(src, 'X,Y', 'n(X) * (X is 0 * Y)') == sympy.oo
        assert sizes(src, 'X,Y,Z', 'n(X) * n(Z) * (Z is X * Y)') == sympy.oo
        assert sizes(src, 'X,Y', 'n(X) * (Y is X / 2)') == n
        assert sizes(src, 'X,Y', 'n(X) * (Y is X / 0)') == sympy.oo
        # `"" is "a" * -1`, and the same for every other string.  With the number first, Y cannot be a string.
        assert sizes(src, 'X,Y', 'n(X) * (X is Y * -1)') == sympy.oo
        assert sizes(src, 'X,Y', 'n(X) * (X is -1 * Y)') == n
        assert sizes(src, 'X,Y', 'n(X) * (X is Y * 2)') == n
        # these have too many solutions
        assert sizes(src, 'X,Y', 'n(X) * (X < Y)') == sympy.oo
        assert sizes(src, 'X,Y,Z', 'n(X) * (X is Y + Z)') == sympy.oo
        # numbers do not have to be integers, so there are infinitely many between X and Z
        assert sizes(src, 'X,Y,Z', 'n(X) * n(Z) * (X < Y) * (Y < Z)') == sympy.oo


def test_builtins_in_programs():
    "The solver finds no more items than the space bound says."
    rules = [f'b(X,Z) += a(X) * (Z is {e}).' for e in
             ('X+1', '3-X', 'X*2', 'X*0', '0*X', 'X/2', '-X', 'abs(X)', 'max(X,1)', 'X < 1', 'X != 0')]
    rules += [f'b(X,Z) += a(X) * (X is {e}).' for e in ('Z+1', '3-Z', 'Z*2', 'Z/2', '-Z', 'abs(Z)')]
    rules += ['b(f(X,Y),Z) += a(X) * a(Y) * (Z is X+Y).', 'b(f(X,Y),Z) += a(X) * a(Y) * (Z is X*Y).', 'b(X,Z) += a(X) * (Z = f(X)).']
    data = Program('a(0). a(1). a(2). a(-1). a(-2). a(0.5).')
    for r in rules:
        p = Program(r + ' inputs: a(_).')
        S = p.type_analysis('a(X) :- n(X). inputs: n(_).')
        items = [x for x in (Program(r) + data).solve() if x.head.fn == 'b']
        assert items
        assert len(items) <= S.size().x.subs({n: 6}) - 6 < sympy.oo, r
        assert len(items) <= S.runtime(list(p)).x.subs({n: 6}) < sympy.oo, r


@pytest.mark.parametrize('rules, size, times', [
    ('b(Z) += a(X) * (Z is X+1).', n, [2*n + 1]),
    ('b(Y,Z) += a(X) * a(Y) * (Z is X+Y).', n**2, [2*n**2 + n + 1]),
    ('b(Z) += a(X) * (Z is X+1). c(W) += b(Z) * (W is Z+1).', 2*n, [2*n + 1, 2*n + 1]),
    # recursion that only filters, or that takes its values from below
    ('b(Z) += a(X) * (Z is X+1). e(Z) += b(Z). e(Z) += e(Z) * a(Z).', 3*n, None),
    ('b(Z) += a(X) * (Z is X+1). e(Z) += a(Z). e(Z) += e(X) * b(Z).', 3*n, None),
    # this one counts forever
    ('b(X) += a(X). b(Z) += b(X) * (Z is X+1).', sympy.oo, None),
    ('b(X) += c(X). c(Z) += b(X) * (Z is X+1). c(X) += a(X).', sympy.oo, None),
    # items with a free variable
    ('b(I,I) += 1.', sympy.oo, None),
    ('b(X,I) += a(X). c(I) += b(X,I).', sympy.oo, None),
])
def test_local_variables(rules, size, times):
    "The types cannot mention the local variables of a rule, but the space bound looks at its body."
    p = Program(rules + ' inputs: a(_).')
    S = p.type_analysis('a(X) :- n(X). inputs: n(_).')
    assert sympy.expand(S.size().x) == size + n
    if times is not None:
        assert [sympy.expand(S.runtime([r]).x) for r in p] == times


def test_unknown_relations_are_infinite():
    "Only items have rules to count."
    [r] = p = Program('b(X) += a(X) * (Y is X+1). inputs: a(_).')
    S = p.type_analysis('a(X) :- n(X). inputs: n(_).')
    assert S.count_items(r.body[1], ()) == sympy.oo
    assert S.count_items(Term('q', 1, Var('X')), ()) == sympy.oo


def test_useful_items():
    "This analysis has no types for the items that are not useful, so there is nothing to count."
    p = Program('goal += b(Z). b(Z) += a(X) * (Z is X+1). inputs: a(_). outputs: goal.')
    S = p.usefulness_analysis(input_type='a(X) :- n(X). inputs: n(_).')
    assert S.size().x == sympy.oo


def test_random_programs_with_local_variables():
    """Programs with arithmetic and recursion:  the solver finds no more items than the space bound says, and no rule
    fires more often than its time bound says."""
    finite = 0
    X, Y, Z = map(Var, 'XYZ')
    values = [Term('+', X, 1), Term('+', Y, 1), Term('+', X, Y), Term('-', 2, X), Term('*', X, Y), Term('*', X, 0),
              Term('abs', X), Term('min', X, Y)]
    for seed in range(150):
        rng = random.Random(seed)
        rules = []
        for i in range(3):
            for _ in range(rng.choice([1, 2])):
                body = [Term('a', X), Term('a', Y)]
                # subgoals from below, or the same relation again
                body += [Term(rng.choice(['a', *(f'b{k}' for k in range(i))]), rng.choice([X, Y])) for _ in range(2)]
                body.append(Term('is', Z, rng.choice(values)) if rng.random() < .7 else Term('=', Z, X))
                if rng.random() < .2: body.append(Term(f'b{i}', rng.choice([X, Z])))
                rules.append(Rule(Term(f'b{i}', Z), *body))
        p = Program(rules, inputs=Program('a(_).'))
        data = rng.sample(range(-3, 4), rng.randrange(1, 5))
        S = p.type_analysis('a(X) :- n(X). inputs: n(_).')
        size = S.size().x.subs({n: len(data)})
        if size == sympy.oo: continue         # may really have infinitely many items
        finite += 1
        facts = defaultdict(set)
        for x in (Program(rules, semiring=Boolean) + Program([Rule(Term('a', x)) for x in data], semiring=Boolean)).solve():
            facts[x.head.signature].add(tuple(x.head.args))
        assert sum(map(len, facts.values())) <= size, [seed, p]
        for r in p:
            [builtin] = [b for b in r.body if is_builtin(b)]
            fired = [e for e in solutions([b for b in r.body if b is not builtin], facts) if answers(Subst(e)(builtin), [])]
            assert len(fired) <= S.runtime([r]).x.subs({n: len(data)}), [seed, r]
    assert finite > 75

#_______________________________________________________________________________
# Type analysis

CKY = Program("""
phrase(X,I,K) += rewrite(X,Y,Z) * phrase(Y,I,J) * phrase(Z,J,K).
phrase(X,I,K) += rewrite(X,Y) * phrase(Y,I,K).
phrase(X,I,K) += rewrite(X,Y) * word(Y,I,K).
goal += phrase("ROOT", 0, N) * length(N).
""")

def cky(sizes):
    return CKY.type_analysis("""
    word(X,I,K) :- at(X,I,K), w(X), n(I), n(K), (I < K).
    rewrite(X,Y,Z) :- k(X), k(Y), k(Z).
    rewrite(X,Y) :- k(X), k(Y).
    rewrite(X,Y) :- k(X), w(Y).
    length(I) :- n(I).
    inputs: k(_); n(_); w(_); (_ < _); at(_,_,_).
    """, """
    k("ROOT").  n(0).
    (I < K) :- (I < J), (J < K).
    $fail :- k(X), w(X).
    $fail :- (I < J), (J < I).
    $fail :- (I < I).
    """, sizes=sizes)


def test_cky():
    basic = 'sizes: n, k, w. |k(X)| <= k. |n(I)| <= n + 1. |w(X)| <= w.'
    values = {n: 50, k: 20, w: 1000}
    def costs(S): return [S.runtime([r]).x.subs(values) for r in S._program]
    before = costs(cky(basic))
    after = costs(cky(basic + '|at(X,I,K)| <= n. |at(X,+I,K)| <= 1. |at(X,I,+K)| <= 1.'))
    assert before[2] > 50 * 10**6
    assert after[2] <= 50 * (20 + 1) + 1
    assert after[0] == before[0] and after[1] == before[1] and after[3] == before[3]


def test_undeclared():
    S = cky('sizes: n. |n(I)| <= n.')
    with pytest.warns(UserWarning, match='no size is declared for .*k/1'):
        assert S.size().x == sympy.oo
    with warnings.catch_warnings():
        warnings.simplefilter('error')
        cky(None).size()
        cky('sizes: n, k, w. |k(X)| <= k. |n(I)| <= n. |w(X)| <= w.').size()     # `at` is not needed


def test_unknown_constraint():
    with pytest.raises(SizeError, match='There is no constraint word/3'):       # an item
        cky('sizes: n. |word(X,I,K)| <= n.')
    with pytest.raises(SizeError, match='There is no constraint n/2'):
        cky('sizes: n. |n(X,Y)| <= n.')


def test_name_clash():
    "We used to lose the types of `a` here."
    p = Program('a(X,I) += word(X,I) * b(X).')
    with pytest.raises(ValueError, match='Rename the constraint'):
        p.type_analysis('word(X,I) :- word(X,I), w(X), n(I). b(X) :- w(X). inputs: word(_,_); w(_); n(_).')


def test_shared_type():
    """What the first subgoal says about its variables has to reach the second one:  B=0 leaves only one of the types."""
    p = Program('p(I,0) += e(I). p(I,1) += e(I). goal += p(I,B) * p(J,B). inputs: e(_).')
    S = p.type_analysis('e(I) :- n(I). inputs: n(_).')
    *_, r = p
    assert sympy.expand(S.runtime([r]).x) == 2*n**2 + 2*n + 1

