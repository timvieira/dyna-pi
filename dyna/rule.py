from collections import Counter
from dyna.term import Term, term_vars, canonicalize, fresh, snap, Var, Product, Subst, FAIL, is_var

from functools import cached_property, lru_cache
from itertools import permutations
from dyna.util import FrozenBag, OrderedSet
from dyna.dom import is_dom, sum_over
from semirings import Free, base

def fn(x): return x.fn if isinstance(x, Term) else x


#def term_signature(x):
#    return canonicalize(x)
#    return Term(x.fn, x.arity) if isinstance(x, Term) else Term("$const", x)
def term_signature(x):
    # Need to wrap constants in term to use the right comparison operation...
    # A variable can be a factor too, as in `goal += f(X) * X`.  Which variable it is does not show here; `Rule.same` checks.
    x = snap(x)
    return canonicalize(x) if isinstance(x, (Term, Var)) else Term("$const", x)


def is_const(x):
    return not isinstance(snap(x), (Var, Term))


def to_value(x, semiring, label=None):
    """The value of the constant `x` in `semiring`.  Values of `semiring` stay as they are.

    A numeral has no meaning of its own.  `semiring.lift` gives it one, and that fixes the homomorphism from `Free`."""
    x = snap(x)
    if isinstance(x, Free): return x if semiring is Free else x.map(semiring, lambda g: semiring.lift(g, label))
    return x if isinstance(x, base.Semiring) else semiring.lift(x, label)


class Rule(Term):
    """
    Rule is a pair of a `head` and a `body`, which may contain variables.
    The `body` is a `Product` of subgoals.
    """

    # WARNING: This rule caches some quantities (folds_by, signature, equality),
    # which will become stale if the variables in this rule are mutated through
    # unification.

    def __init__(self, head, *body):
        self.head = head
        self.body = Product(body)
        super().__init__(head, *body)

    @cached_property
    def analyzer(self):
        return RuleAnalyzer_(self)

    def lift(self, semiring):
        "Apply the homomorphism to `semiring` that sends each numeral `x` to `semiring.lift(x, head)`."
        body = [to_value(x, semiring, self.head) if is_const(x) else x for x in self.body]
        if all(x is y for x, y in zip(body, self.body)): return self
        return Rule(self.head, *body)

    def derive(self, head, *body, using=()):
        """A rule made out of this one and the rules in `using`.  It sums over all of their variables.

        A step that changes a rule should build the new one with this, and not with `Rule`.  Then it
        cannot lose a variable (see `dyna/dom.py`)."""
        return sum_over([self, *using], head, *body)

    def solve_equations(self):
        "Solve each subgoal `x = y` of the rule by unification.  Returns a list with the new rule, or none if one fails."
        return [fresh(self.derive(self.head, *body)) for body in self.body.snap_unifications()]

    def is_const(self):
        "Doe this rule's body only contain constant values?"
        return sum(not is_const(y) for y in self.body) == 0

    def is_linear(self):
        "Is this rule linear (i.e., does it have at most one subgoal)?"
        return sum(not is_const(y) for y in self.body) == 1

    #___________________________________________________________________________
    # Equality

    # We could inline constants, e.g., f(3, Y) -> (3, None), or something similar;
    # Note that if we want argument order invariance, we'd have to sort the tuple.
    @cached_property
    def signature(self):
        "Compute rule signature"
        return (term_signature(self.head), FrozenBag(term_signature(x) for x in self.body))

    @cached_property
    def _body_fns(self):
        return Counter([fn(x) for x in self.body])

    @cached_property
    def _hash_cache(self):
        return hash(self.signature)

    def same(self, other):
        "Rule equality modulo variable renaming and subgoal reordering."
        if self is other: return True
        if self._hash_cache != other._hash_cache: return False
        #if self.signature != other.signature: return False
        if not term_vars(self).isdisjoint(term_vars(other)): other = fresh(other)
        s = Subst().cover(self.head, other.head)
        return any(
            (s != FAIL and s.is_non_specializing() and s(self.head) == other.head)
            for s in self.body._match_comm(
                    other.body, range(len(self.body)),
                    frozenset(range(len(other.body))),
                    s,
            )
        )

#    def round(self, precision):
#        import warnings
#        warnings.warn('We are going to retire this method as soon as possible; use metric for comparisons.')
#        return Rule(self.head, *[round(x, precision) if is_const(x) else x
#                                 for x in self.body])

    #___________________________________________________________________________
    # Utils / Manipulation / Inference / Transformation

    def unfold(self, j, defs):
        return self.to_program().unfold(0, j, defs=defs)

    def to_program(self):
        from dyna import Program
        return Program([self])

    def folds_by(self, r):
        "Ways to fold the definition `r` into this rule.  Arguments that `r` does not use get an arbitrary value."
        return {t.close() for t in self.open_folds_by(r)}

    @lru_cache
    def open_folds_by(self, r):
        """
        Ways to fold the definition `r` into this rule, with the arguments that
        `r` does not use left open (see `FoldedRule.unused`).
        """

        folds = set()

        for (subst, align, remaining) in r.body.covers(self.body):
            R = subst(r)
            #assert subst(s) == s

            rest = Product([self.body[k] for k in remaining])

            # A head variable that is not in the body of `r` is an argument that
            # `r` does not use: its value is the same whatever we put there.  We
            # cannot leave a variable, as that would sum over all its values:
            #
            #   goal += b(X) * c(X) * d(Z).
            #   foo(X,Y) += b(X) * c(X).   % Y is not used
            #
            #   goal += foo(X,Y) * d(Z).   % unfolds to b(X) * c(X) * d(Z) * inf.
            #
            # Another rule for `foo` may use the argument, and then only one
            # value is right.  So we record it as open here; `merge` and `close`
            # fill it in.
            unused = {v: fresh(v) for v in term_vars(r.head) - term_vars(r.body)}
            R = Subst(unused)(R)

            t = FoldedRule(

                head = self.head,
                left = Product(),
                subgoal = R.head,
                right = rest,

                folded = self,
                folder = r,
                subst = subst,
                align = align,
                remaining = sorted(remaining),
                unused = tuple(unused.values()),

            )

            #assert term_vars(t) <= term_vars(self), 'should not happen'

            # Safety check: reversibility condition, this is much slower
            # because of copy-overhead and equality testing
            #from dyna import Program
            #[foo] = t.unfold(0,defs=Program([r]))
            #safe = foo.same(self)

            # Safety check: variable-locality condition.  `r` sums over its
            # locals, so the fold must drop exactly those: `subst` has to pair
            # them one-to-one with the variables that are in `self` but not in `t`.
            summed = term_vars(r.body) - term_vars(r.head)
            dropped = term_vars(self) - term_vars(t)
            if len(summed) == len(dropped) and set(map(subst, summed)) == set(dropped):
                folds.add(t)

        return folds


# Rule with lots of bookkeeping
# TODO: I don't like this class, we should keep bookkeeping elsewhere.
class FoldedRule(Rule):

    def __init__(self, head, left, subgoal, right,
                 folded, folder, subst, align, remaining, unused=()):

        self.left = left
        self.subgoal = subgoal
        self.right = right

        super().__init__(head, *left, subgoal, *right)

        self.folded = folded
        self.folder = folder
        self.subst = subst
        self.align = align
        self.remaining = remaining
        self.unused = unused     # variables that stand for arguments that are still open

        self.j = len(self.left)

    def fresh(self, m):
        return FoldedRule(
            m(self.head),
            m(self.left),
            m(self.subgoal),
            m(self.right),
            folded=self.folded,
            folder=self.folder,
            subst=self.subst,
            align=self.align,
            remaining=self.remaining,
            unused=tuple(m(v) for v in self.unused),
        )

    def close(self):
        "Give the open arguments an arbitrary value."
        return Subst({v: "junk" for v in self.unused})(self) if self.unused else self

    def merge(self, other):
        """
        The ways to read `self` and `other` as one folded rule, where an open
        argument of one takes the value that the other has there.  The rules'
        own variables may be renamed, but not merged or given a value.
        """
        other = fresh(other)
        if self.subgoal.signature != other.subgoal.signature or len(self.right) != len(other.right): return
        unused = {*self.unused, *other.unused}
        mine = [v for v in term_vars(self) if v not in unused]
        theirs = [v for v in term_vars(other) if v not in unused]
        if len(mine) != len(theirs): return

        # First match what both rules know.
        known = [k for k, ab in enumerate(zip(self.subgoal.args, other.subgoal.args))
                 if unused.isdisjoint(term_vars(ab))]
        def facts(t): return Product([Term('$known', t.head, *[t.subgoal.args[k] for k in known]), *t.right])

        for subst, _, _ in facts(other).covers(facts(self)):
            names = {v: subst(v) for v in theirs if v in subst}
            if not _is_renaming(names): continue
            # A variable that only one of the rules shows in an open argument of
            # the other can correspond to any such variable of the other.
            rest = [v for v in mine if v not in set(names.values())]
            for order in permutations(rest):
                rename = Subst({**names, **dict(zip([v for v in theirs if v not in names], order))})
                fill = Subst().mgu(rename(other.subgoal), self.subgoal)
                if fill is FAIL: continue
                back = {fill(v): v for v in mine}
                if len(back) < len(mine) or not all(is_var(v) for v in back): continue
                subgoal = Subst({x: v for x, v in back.items() if x is not v})(fill(self.subgoal))
                yield FoldedRule(
                    self.head, self.left, subgoal, self.right,
                    folded=self.folded, folder=self.folder, subst=self.subst, align=self.align, remaining=self.remaining,
                    unused=tuple(v for v in term_vars(subgoal) if v in unused),
                )

    def sub(self, s):
        return FoldedRule(
            s(self.head),
            s(self.left),
            s(self.subgoal),
            s(self.right),
            folded=self.folded,
            folder=self.folder,
            subst=self.subst,
            align=self.align,
            remaining=self.remaining,
            unused=tuple(v for v in map(s, self.unused) if is_var(v)),
        )


def _is_renaming(m):
    "Does the dictionary `m` map to variables, one-to-one?"
    return all(is_var(v) for v in m.values()) and len(set(m.values())) == len(m)


class RuleAnalyzer_:
    def __init__(self, r):
        #assert isinstance(r, Rule), r
        out_vars = term_vars(r.head)
        # map from variables to factors
        vs = term_vars([r.head, *(x for x in r.body if not is_dom(x))])    # `$dom` costs nothing
        v2f = {v: [] for v in vs}
        fs_with_vars = OrderedSet()        # indices of factors that contain at least one variable
        for i, x in enumerate(r.body):
            if is_dom(x): continue
            for v in term_vars(x):
                v2f[v].append(i)
                fs_with_vars.add(i)

        # only counting factors -- i.e., subgoals, which must be the rhs.
        self.v2f = v2f
        self.rule = r
        self.head = r.head
        self.vs = vs
        self.body_vars = term_vars(r.body)
        self.local_vars = vs - out_vars
        self.out_vars = out_vars
        self.degree = len(vs)

        # If there is a factor that every local variable depends on, then we
        # cannot eliminate any variable.  For example,
        # hadamard products like f(X,Y) * g(X,Y) have no variables to eliminate
        # goal(X,Y,Z) += f(X,Y,Z) also has no variables we can eliminate
        can_elim = OrderedSet()
        for v in self.local_vars:
            if set(self.v2f[v]) < set(fs_with_vars):
                can_elim.add(v)
        self.can_elim = can_elim

    def __repr__(self):
        return f'RuleAnalyzer(`{self.rule}`, degree={self.degree}, can_elim={self.can_elim})'
