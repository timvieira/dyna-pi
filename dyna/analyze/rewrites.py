"""
Implementation of the rewrite-based simple type system.
"""
from collections import defaultdict
from itertools import combinations, product

from dyna.term import Term, fresh, term_vars, Subst, is_var, generalizer, deref, snap, Var, MostGeneralSet
from dyna.program import Program, Rule
from dyna.propagate import ConstraintPropagation, Definitions, is_compound, scons, subterms

# We can encode fundeps with this scheme.  For example,
# W=W' :- word(W,I,J), word(W',I,J').
# sum(1,I,J) :- word(W,I,J).
#
# which together with a fundep on sum implies that the first rule's body also implies J=J'
#
# _ :- n("ROOT").  means that n("ROOT") is a contradiction (we can derive all constraints, so the type is empty).
# This branch is not very useful in backward chaining, though.   Using it to elaborate a type will just result in an empty branch of that type.
# The point of writing this is just to show that we don't need to create special fail head for such rules.
# In practice, I think we should use the syntactic sugar !n("ROOT").
# (or ~n("ROOT") if we think ! looks too confusingly like an assertion).

# Constraints that are not about data
INTERNAL = {('$bound', 1), ('$free', 1), ('=', 2)}


def equal_vars(X, bindings):
    "The variables that the equations in `bindings` make equal to `X`, directly or through others; includes `X`."
    reached = {X}
    agenda = [X]
    while agenda:
        Y = agenda.pop()
        for [_, A, B] in bindings:
            for Z, W in [(A, B), (B, A)]:
                if Z == Y and is_var(W) and W not in reached:
                    reached.add(W)
                    agenda.append(W)
    return reached


def clash(x, y):
    "Do `x` and `y` differ in a way that no substitution can repair?"
    x = snap(x); y = snap(y)
    if isinstance(x, Var) or isinstance(y, Var): return False
    if isinstance(x, Term) and isinstance(y, Term):
        return x.signature != y.signature or any(map(clash, x.args, y.args))
    return x != y


class Rewrites:
    """What the parametric constraints mean, and the operations on simple types that depend on it.

    `rules` and `definitions` are explained in `dyna/propagate.py`."""

    def __init__(self, rules='', definitions=''):
        if isinstance(rules, str): rules = Program(rules)
        self.definitions = Definitions(definitions)
        self._cache = {}
        self.cp = ConstraintPropagation(
            rules,
            definitions = self.definitions,
            # the rule below is redundant, but it is in contrast to the "no free merge" case
            # $bound(X) :- $free(X), $bound(X).
            propagation_hooks = [self._propagation_hook_bound]
        )

        # Sometimes free and bound don
        self.cp_no_free_merge = ConstraintPropagation(
            rules + Program("$fail :- $free(X), $bound(X)."),
            definitions = self.definitions,
            propagation_hooks = [self._propagation_hook_bound]
        )

    @staticmethod
    def _propagation_hook_bound(cp, driver):
        # XXX: bound means ground...
        def rec_bound(x):

            # TODO: clean up this method so that it doesn't have this rec_bound
            # helper.  I think we can use ordinary recursion
            # (_propagation_hook_bound -> _propagation_hook_bound).

            if is_var(x): cp.update(Term('$bound', x))
            if not isinstance(x, Term): return
            if x.fn != '$bound': cp.update(Term('$bound', x))
            for y in x.args: rec_bound(y)

        if isinstance(driver, Term) and driver.fn == '$bound':
            rec_bound(driver)

    def __repr__(self):
        return f'{self.__class__.__name__} {Program(self.cp.rules)}'

    def __call__(self, R, drop_checked=False, USE_INSTS=True, ALLOW_FREE_MERGE=True, drop_built=True, terms=(), keep=()):
        """Propagate the constraints of the simple type `R`.  Returns None if `R` is empty.

        `drop_built` leaves out constraints that others in the result add up to, such as `ks([X|Xs])` next to `k(X)` and
        `ks(Xs)`.  `terms` and `keep` are for `ConstraintPropagation`."""
        assert isinstance(R, Rule), R
        R = deref(R)
        cp = self.cp_no_free_merge if not ALLOW_FREE_MERGE else self.cp

        chart = cp(R.body, terms=[*R.head.args, *terms], keep=keep)
        if chart is None: return
        subst = cp.subst
        chart = {x for x in chart if isinstance(x, Term)}

        drop = set()
        if drop_checked: drop |= cp.checked
        if drop_built: drop |= cp.built

        # The issue we have with intersection (i.e., the reason why we have
        # ALLOW_FREE_MERGE=False) is that we actually do truly have intersection (subsumption
        # actually) when we have a free variable.  It really is the case that f(X:free) is a
        # superset of f(X:int) and everything else!  So the behavior is correct.  The problem
        # is that we are being sneaky with the not merging these free things.
        if USE_INSTS:

            bound_vars = {x.args[0] for x in chart if x.fn == '$bound'}
            free_vars = {x.args[0] for x in chart if x.fn == '$free'}
            got_bound = {X for X in bound_vars | free_vars if not is_var(X)}

            # drop $bound if its argument is already bound (equiv to dropping a checked constraint)
            for X in bound_vars & got_bound:
                drop.add(Term('$bound', X))

            if ALLOW_FREE_MERGE:
                # drop $free(X) if X is bound directly by unification or by any
                # non-$free constraint (equiv to dropping a checked constraint)
                for X in free_vars & got_bound:
                    drop.add(Term('$free', X))

                # (equiv to dropping a checked constraint)
                for X in free_vars:
                    #if not all((y.fn == '$free' or X not in term_vars(y)) for y in chart):   # <=== equivalent condition
                    if any((y.fn != '$free' and X in term_vars(y)) for y in chart):
                        drop.add(Term('$free', X))

            if not ALLOW_FREE_MERGE:

                # Fail when $free(X) has X is bound directly by unification or
                # by any non-$free constraint. Each free variables must be
                # distinct, otherwise they are not *free* they are *equality
                # constrained*.

                if free_vars & got_bound: return

                # We have a problem if there is more than 1 variable equal to `X`.
                if any(len(equal_vars(X, cp.bindings)) > 2 for X in free_vars):
                    return

                if not all((y.fn == '$free' or X not in term_vars(y)) for y in chart for X in free_vars):
                    return

        return Rule(subst(R.head), *(chart - drop))

    def intersect(self, r, s, ALLOW_FREE_MERGE=False):
        "Compute the intersection of simple types `r` and `s`."
        s = fresh(s)
        assert isinstance(r, Rule) and isinstance(s, Rule), [r, s]
        subst = Subst().mgu(r.head, s.head)
        if subst is Subst.FAIL: return None
        return self(Rule(r.head, *r.body, *s.body, *scons(subst)),
                    ALLOW_FREE_MERGE=ALLOW_FREE_MERGE)

    def covers(self, r, s):
        """Return true if `r ⊇ s`: some substitution turns the head of `r` into the head of `s`, and the body of `r` then
        follows from the body of `s`."""
        if clash(r.head, s.head): return False
        r = fresh(r)

        # Propagation can instantiate `s`, so do it first.
        S = self._propagated(s)
        if S is None: return True
        theta = Subst().cover(r.head, S.head)
        if theta is Subst.FAIL: return False

        # The common case: every constraint of `r` is something that `S` says.
        facts = set(S.body)
        def says(x): return x in facts or x.fn == '$bound' and all(Term('$bound', v) in facts for v in term_vars(x))
        if not any(x.fn == '$free' for x in facts) and all(x.fn != '$free' and says(x) for x in theta(r.body)):
            return True

        # Add the constraints of `r`.  They may not say anything new about the variables of `S`.
        T = self(Rule(S.head, *S.body, *r.body, *scons(theta)), ALLOW_FREE_MERGE=False,
                 drop_checked=True, drop_built=False, keep=term_vars(S))
        if T is None or T.head != S.head: return False

        new = set(T.body) - facts
        if not any(is_compound(t) for x in new for t in x.args): return not new

        # `T` mentions terms that `S` does not, so ask what `S` says about them.
        S = self(S, drop_checked=True, drop_built=False, terms={t for x in new for t in x.args})
        return new.issubset(S.body)

    def _propagated(self, s):
        "All that follows from the simple type `s`.  We compare the same types many times, so we remember the answer."
        if s not in self._cache:
            if len(self._cache) > 1000: self._cache.clear()
            self._cache[s] = self(s, drop_checked=True, drop_built=False)
        return self._cache[s]

    def same(self, r, s):
        return self.covers(r, s) and self.covers(s, r)  # pylint: disable=W1114

    def disjoint(self, r, s):
        return self.intersect(r, s) is None

    def dedup(self, p):
        """
        Remove redundant simple types in `p`.  A simple type r ∈ p is redundant
        if ∃ s ∈ p : s ⊇ t.
        """
        assert isinstance(p, Program), p
        new = MostGeneralSet(p, self.covers)
        return p.spawn(new.xs)

    # TODO: use the hash-bucketing trick to speed this up.
    def disjoin(self, p):
        "Return an disjoint estimate of p."
        tmp = set(p)
        while True:
            for r, s in combinations(tmp, 2):
                if self.intersect(r, s):
                    t = self.anti_unifier(r, s)
                    tmp.remove(r)
                    tmp.remove(s)
                    tmp.add(fresh(t))
                    break
            else:
                return p.spawn(tmp)

    def pull(self, head, *sides):
        """The most specific simple type with this `head` that covers all `sides`.

        Each side is a pair of a substitution that maps the `head` to the head of a simple type, and the propagated body of
        that type.  We keep the constraints on variables of the `head` that hold on every side."""
        vs = term_vars(head)
        by_signature = [defaultdict(list) for _ in sides]
        for index, [_, body] in zip(by_signature, sides):
            for x in body:
                if x.signature not in INTERNAL: index[x.signature].append(x)

        def preimages(*xs):
            "All terms over the variables of the head that each side maps to the respective one of `xs`."
            for v in vs:
                if all(s(v) == x for x, [s, _] in zip(xs, sides)): yield v
            x, *rest = xs
            if isinstance(x, Term):
                if all(isinstance(y, Term) and y.signature == x.signature for y in rest):
                    for args in product(*(list(preimages(*ys)) for ys in zip(*(y.args for y in xs)))):
                        yield Term(x.fn, *args)
            elif not is_var(x) and all(x == y for y in rest):
                yield x

        body = set()
        for sig in set(by_signature[0]).intersection(*by_signature):
            for xs in product(*(index[sig] for index in by_signature)):
                for args in product(*(list(preimages(*ys)) for ys in zip(*(x.args for x in xs)))):
                    body.add(Term(sig[0], *args))

        # Drop ground constraints (i.e., assume they succeed).
        return Rule(head, *(x for x in body if term_vars(x)))

    def anti_unifier(self, r, s):
        """Return the most specific simple type `t` such that `t ⊇ r and t ⊇ s`.

        The head is the most specific generalization of the heads: a variable for each pair of subterms that disagree.
        So `t` is the product of `r` and `s`, seen as conjunctive queries, after propagation.

        Constraints on local variables are dropped, as everywhere in the type analysis, and so are `$bound` and `$free`."""

        # Constraints can imply equations (e.g., functional dependencies), which the heads must show.
        r1 = self(fresh(r), USE_INSTS=False, drop_built=False)
        s1 = self(fresh(s), USE_INSTS=False, drop_built=False)
        if r1 is None: return fresh(s)
        if s1 is None: return fresh(r)

        pairs = {}
        head = generalizer(r1.head, s1.head, pairs)
        left = Subst({v: x for (x, _), v in pairs.items()})
        right = Subst({v: y for (_, y), v in pairs.items()})
        return self.simplify(self.pull(head, (left, r1.body), (right, s1.body)))

    def simplify(self, r):
        "Leave out constraints on compound terms that follow from the others, such as `ks([X|Xs])` from `k(X)` and `ks(Xs)`."
        body = set(r.body)
        for x in sorted(body, key=lambda x: -sum(1 for a in x.args for _ in subterms(a))):
            if any(map(is_compound, x.args)) and self.cp.explains(body - {x}, x): body.remove(x)
        return Rule(r.head, *body)
