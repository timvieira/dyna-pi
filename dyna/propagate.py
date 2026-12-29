"""
Constraint propagation: what follows from a set of constraints?

The rules are Horn rules over constraints.  They come in two forms.

 - `rules`: one-way rules, such as `(I < K) :- (I < J), (J < K).`  The head may be `$fail` (a contradiction) or an
   equation, such as `Y=Y1 :- e(X,Y), e(X,Y1).` for a functional dependency.

 - `definitions`: what a relation means, for *every* argument, such as

       ks([]).
       ks([X|Xs]) :- k(X), ks(Xs).

   We use a definition in both directions.  Given `ks([X|Xs])`, we take it apart into `k(X)` and `ks(Xs)`.  Given `k(X)`
   and `ks(Xs)`, we build `ks([X|Xs])`.  And if no case can match, it is a contradiction: `ks(0)` is impossible.

Building could go on forever: there is always a longer list.  So propagation is *local*: we conclude something about a
compound term only if that term already occurs in the problem.  So it terminates, and the only question is whether it
misses anything.  `ConstraintPropagation.overlaps` checks a condition under which it does not.  See
`docs/local-propagation.md` for the proofs and the limitations.
"""
from collections import defaultdict, deque
from itertools import combinations

from arsenal import colors
from dyna.pretty import PrettyPrinter
from dyna.term import Term, fresh, Var, Subst, snap, term_vars, unifies, is_ground
from dyna.program import Program
from dyna.rule import Rule
from dyna.builtin import Builtins, cmps


FAIL = Term('$fail')
COMPARISONS = {(op, 2) for op in cmps}


def scons(subst):
    return tuple(Term('=', X,Y) for X,Y in subst.items())


def subterms(x):
    "All terms inside of `x`, including `x`."
    x = snap(x)
    yield x
    if isinstance(x, Term):
        for y in x.args:
            yield from subterms(y)


def is_compound(x):
    "Is `x` built from other terms?  A term without arguments, such as `[]`, is a constant."
    return isinstance(x, Term) and x.arity > 0


def is_builtin_constraint(x):
    return isinstance(x, Term) and (x.signature in COMPARISONS or x.signature == ('is', 2))


def builds(r):
    "Is the conclusion of the rule `r` about a compound term?  Equations and builtins do not count, as they do not hold data."
    x = snap(r.head)
    return isinstance(x, Term) and x.signature != ('=', 2) and not is_builtin_constraint(x) and any(is_compound(snap(a)) for a in x.args)


class Contradiction(Exception):
    "The constraints cannot all be true."


class Definitions:
    """The meaning of some relations, as a program.  For each item, at most one rule applies, and its body says when the
    item is true.  An item that no rule can match is false."""

    def __init__(self, rules):
        if isinstance(rules, str): rules = Program(rules)
        self.rules = [fresh(Rule(r.head, *(b for b in r.body if isinstance(b, Term) or b not in (rules.semiring.one, rules.semiring.lift(1))))) for r in rules.snap_unifications()]
        self.cases = defaultdict(list)
        for r in self.rules:
            self.cases[r.head.signature].append(r)
        for rs in self.cases.values():
            for r in rs:
                if not all(isinstance(b, Term) for b in r.body):
                    raise ValueError(f'the body of a definition may only have constraints: {r}')
                if not term_vars(r.body) <= term_vars(r.head):
                    raise ValueError(f'a definition may not have local variables: {r}')
                known = {t for a in r.head.args for t in subterms(a)}
                if any(is_compound(snap(a)) and term_vars(a) and a not in known
                       for b in r.body if not is_builtin_constraint(b) for a in b.args):
                    raise ValueError(f'the body of a definition may only have terms that the head has: {r}')
            for r, s in combinations(rs, 2):
                if unifies(r.head, fresh(s.head)):
                    raise ValueError(f'the cases of a definition may not overlap: {r} and {s}')

    def __contains__(self, x):
        return isinstance(x, Term) and x.signature in self.cases

    def unfold(self, x):
        """The constraints that `x` is equivalent to.  None if we cannot tell yet, because `x` is not instantiated enough.
        Raises `Contradiction` if `x` is false."""
        possible = False
        for r in self.cases[x.signature]:
            s = Subst().cover(r.head, x)
            if s is not Subst.FAIL:
                return s(r.body)
            possible = possible or unifies(fresh(r.head), x)
        if not possible: raise Contradiction()

    def instances(self, terms):
        "Every case, for all arguments in `terms`: pairs of an item and its body."
        for rs in self.cases.values():
            for r in rs:
                for s in _instances(r.head, terms):
                    yield s(r.head), s(r.body)


class ConstraintPropagation:
    """Calling this object on a collection of constraints returns the set of everything that follows from them, or None if
    they are contradictory.  Then these attributes describe the result:

      chart     what is returned; it is closed under the rules, and its variables are the ones that `subst` leaves
      subst     the substitution that solves all equations
      bindings  the equations, as they were found
      checked   constraints on builtins that were evaluated, and are true
      built     constraints that were only found by building; what they were built from is also in the chart
    """

    DEBUG = 0

    def __init__(self, rules='', debug=0, propagation_hooks=(), definitions=''):
        if isinstance(rules, str): rules = Program(rules)
        self.rules = [fresh(r) for r in rules]      # with variables that no problem can have
        self.definitions = definitions if isinstance(definitions, Definitions) else Definitions(definitions)
        self.propagation_hooks = list(propagation_hooks)

        # Terms that the rules mention count as terms of every problem.  There are finitely many.
        self.known_terms = {t for r in [*self.rules, *self.definitions.rules] for x in (r.head, *r.body)
                            if isinstance(x, Term) for a in x.args for t in subterms(a) if not term_vars(t)}
        self._by_subgoal = defaultdict(list)
        self._builders = [r for r in self.rules if builds(r)]
        for r in self.rules:
            if builds(r): continue
            for k, b in enumerate(r.body):
                if isinstance(b, Term): self._by_subgoal[b.signature].append((r, k))

        # TODO: builtins should fall out of program
        self.builtins = Builtins(None)
        self.pp = PrettyPrinter().print
        self.debug = max(debug, self.DEBUG)
        self._reset()

    def _reset(self, keep=()):
        self.chart = set()
        self.subst = Subst()
        self.bindings = []
        self.checked = set()
        self.built = set()
        self.terms = set()             # the terms that occur
        self._keep = set(keep)
        self._index = defaultdict(set)
        self._agenda = deque()

    def __repr__(self):
        return f'{self.__class__.__name__} {Program(self.rules)}'

    #___________________________________________________________________________
    # Main loop

    def __call__(self, D, terms=(), keep=()):
        """`terms` are additional terms to draw conclusions about.  When two variables are equal, one of `keep` stays."""
        assert isinstance(D, (list, tuple, set, frozenset)), D
        self._reset(keep)
        try:
            for t in self.known_terms: self._occurs(t)
            for t in terms: self._occurs(t)
            for x in D: self.update(x)
            for r in self.rules:
                if len(r.body) == 0 and not builds(r): self._conclude(r, Subst())
            while True:
                while self._agenda:
                    x = self._agenda.popleft()
                    if x in self.chart: self._process(x)      # otherwise, an equation has changed it
                if not self._build(): break
        except Contradiction:
            self.chart = None
        return self.chart

    def update(self, x):
        "Add the constraint `x`."
        x = snap(x)
        if isinstance(x, Term) and x.signature == ('=', 2):
            return self._equate(x)
        x = self._solve(x)
        if x == FAIL: raise Contradiction()
        self._add(x)

    def _add(self, x):
        if x in self.chart: return
        if self.debug >= 2: self.pp(colors.magenta % '    push:', x)
        self.chart.add(x)
        self._agenda.append(x)
        if isinstance(x, Term):
            self._index[x.signature].add(x)
            for a in x.args: self._occurs(a)

    def _occurs(self, t):
        self.terms.update(subterms(self._solve(t)))

    def _solve(self, x):
        "Apply the equations that we have found."
        return self.subst(x) if self.subst else x

    def _process(self, x):
        "Everything that follows from `x` directly, or together with the rest of the chart."
        if self.debug >= 1: self.pp(colors.magenta % 'pop', x)
        if not isinstance(x, Term): return
        if is_builtin_constraint(x): self._evaluate(x)
        if x in self.definitions:
            for y in self.definitions.unfold(x) or (): self.update(y)
        for r, k in self._by_subgoal[x.signature]:
            s = Subst().cover(r.body[k], x)
            if s is not Subst.FAIL:
                for s in list(self._join([*r.body[:k], *r.body[k+1:]], s)): self._conclude(r, s)
        for hook in self.propagation_hooks: hook(self, x)

    def _join(self, xs, subst):
        "Expand a conjunctive query against the chart."
        if len(xs) == 0:
            yield subst
        else:
            candidates = self._index[xs[0].signature] if isinstance(xs[0], Term) else self.chart
            for x in list(candidates):
                s = subst.copy().cover(xs[0], x)
                if s is not Subst.FAIL: yield from self._join(xs[1:], s)

    def _conclude(self, r, s):
        if isinstance(snap(r.head), Var): raise Contradiction()      # `X :- body.` concludes everything
        x = s(r.head)
        if x in self.chart: return
        new = term_vars(r.head) - set(s)
        if new: x = Subst({v: Var(v.name) for v in new})(x)          # local variables of the head are new
        self.update(x)

    #___________________________________________________________________________
    # Building

    def _build(self):
        """Conclude something about the compound terms that occur.  Returns true if there is anything new.

        We go from the terms to the rules.  To start from the facts would try all of their combinations."""
        n = len(self.chart)
        for x, body in list(self.definitions.instances(self.terms)):
            if x not in self.chart and all(map(self._holds, body)): self._add_built(x)
        for r in self._builders:
            for s in list(_instances(r.head, self.terms)):
                x = s(r.head)
                if x not in self.chart and any(True for _ in self._join(r.body, s)): self._add_built(x)
        return len(self.chart) > n

    def _add_built(self, x):
        self.built.add(x)
        self._add(x)

    def explains(self, facts, x):
        "Is there a rule or a definition that concludes `x` from `facts` in one step?"
        if x in self.definitions:
            parts = self.definitions.unfold(x)
            return parts is not None and facts.issuperset(parts)
        def join(xs, s):
            return not xs or any(join(xs[1:], s1) for y in facts if isinstance(y, Term) and y.signature == xs[0].signature
                                 for s1 in [s.copy().cover(xs[0], y)] if s1 is not Subst.FAIL)
        for r in self.rules:
            s = Subst().cover(r.head, x)
            if s is not Subst.FAIL and join(r.body, s): return True
        return False

    def _holds(self, x):
        if x in self.chart: return True
        try:
            return is_builtin_constraint(x) and self._answer(x) == {}
        except Contradiction:
            return False       # `x` is false, but nobody said that it is true

    #___________________________________________________________________________
    # Equations

    def _equate(self, x):
        self.bindings.append(x)
        n = len(self.subst)
        self._unify(*x.args)
        if len(self.subst) == n: return
        # Rename everything.  What has changed might match more rules now.
        s = self.subst
        self.terms = {u for t in self.terms for u in subterms(s(t))}
        self.checked = set(map(s, self.checked))
        given = set(map(s, self.chart - self.built))
        self.built = set(map(s, self.built)) - given
        for old in list(self.chart):
            new = s(old)
            if new != old:
                self.chart.remove(old)
                if isinstance(old, Term): self._index[old.signature].remove(old)
                if new == FAIL: raise Contradiction()
                self._add(new)

    def _unify(self, x, y):
        "Extend the substitution so that `x` and `y` are equal.  Terms are finite, so X=f(X) is a contradiction."
        x, y = self._solve(x), self._solve(y)
        if x == y: return
        if isinstance(y, Var) and (not isinstance(x, Var) or x in self._keep and y not in self._keep): x, y = y, x
        if isinstance(x, Var):
            if x in term_vars(y): raise Contradiction()
            self.subst[x] = y
        elif isinstance(x, Term) and isinstance(y, Term) and x.signature == y.signature:
            for a, b in zip(x.args, y.args): self._unify(a, b)
        else:
            raise Contradiction()

    #___________________________________________________________________________
    # Builtins

    def _evaluate(self, x):
        s = self._answer(x)
        if s is None: return
        self.checked.add(x)
        for X, Y in s.items(): self.update(Term('=', X, Y))

    def _answer(self, x):
        """The bindings that make the builtin `x` true.  None if it is not ready.  Raises `Contradiction` if it is false.
        We only run builtins that have at most one answer."""
        if x.fn != 'is' and not is_ground(x): return None      # `c(X) != c(1)` has no answer yet
        q = fresh(x) if x.fn == 'is' else Term('is', True, fresh(x))
        if not self.builtins.is_ready(q): return None
        found = None
        for _ in self.builtins(q):
            assert found is None, 'only semidet constraints should run'
            found = Subst().mgu(x if x.fn == 'is' else Term('is', True, x), fresh(q))
        if found is None: raise Contradiction()
        return found

    #___________________________________________________________________________
    # Does local propagation find everything?

    def overlaps(self):
        """Look for conclusions that local propagation might miss.  Returns two lists.

        `missing`: rules that follow from the others, but only by reasoning about a larger term that need not occur.  For
        example, given `ks([X|Xs]) :- k(X), ks(Xs)` and `z([X|Xs]) :- y(X)` as definitions and the rule
        `z(X) :- ks(X)`, it reports `y(X) :- k(X), ks(Xs)`.  To fix it, add the rule that is reported.

        `unknown`: rules whose form the check does not support.

        If both are empty, propagation finds every consequence (see `docs/local-propagation.md`).  Otherwise the results
        are still correct, but there might be a stronger one."""

        unknown, cases = [], defaultdict(dict)      # constructor => {relation: case}
        for sig, rs in self.definitions.cases.items():
            for r in rs:
                a = snap(r.head.args[0]) if r.head.arity == 1 else None
                # A builtin in the body can be evaluated.  That adds a fact that might be useful without the new term.
                simple = not any(is_builtin_constraint(b) or any(map(is_compound, map(snap, b.args))) for b in r.body)
                if a is None or isinstance(a, Var) or is_compound(a) and not (_flat(a) and simple):
                    unknown.append(r)
                elif is_compound(a):
                    cases[a.signature][sig] = r

        missing = []
        for r in map(fresh, self.rules):
            goals = [b for b in r.body if isinstance(b, Term)]
            if not self._supported(r) or len(goals) != len(r.body):
                unknown.append(r)
                continue
            vs = list(term_vars(r.body))
            for n in range(1, len(vs) + 1):
                for Ys in combinations(vs, n):
                    for con in cases:
                        missing.extend(self._overlap(r, Ys, con, cases[con]))
        return missing, unknown

    def _supported(self, r):
        "Can the check handle this one-way rule?"
        def plain(x): return not any(map(is_compound, map(snap, x.args)))
        if not term_vars(r.head) <= term_vars(r.body): return False
        if not plain(r.head) or r.head.signature == ('is', 2): return False
        # A subgoal such as `ks([X|Xs])` is fine if nobody can build it: then it only takes a term apart.
        return all(isinstance(b, Term) and b.signature != ('is', 2)
                   and (plain(b) or b not in self.definitions and not any(unifies(fresh(q.head), b) for q in self.rules))
                   for b in r.body)

    def _overlap(self, r, Ys, con, cases):
        """Suppose that the variables `Ys` of the rule `r` are a new term, made with the constructor `con`.  The subgoals
        that mention it can only have been built.  Do their parts lead to the same conclusion without the new term?"""
        f, n = con
        parts = [Var(f'Y{i}') for i in range(n)]
        w = Term(f, *parts)
        s = Subst({Y: w for Y in Ys})
        body = []
        for b in r.body:
            if term_vars(b).isdisjoint(Ys): body.append(b)
            elif b in self.definitions and b.signature in cases: body.extend(self.definitions.unfold(s(b)))
            else: return                            # nobody can build this subgoal
        head = s(r.head)
        chart = self(body, terms=[*parts, *(v for v in term_vars(body))])
        if chart is None: return                    # the subgoals contradict each other
        chart, subst = set(chart), self.subst
        if head.signature == ('=', 2):
            if subst(head.args[0]) != subst(head.args[1]): yield Rule(head, *body)
            return
        goals = [head]
        if head != FAIL and w in head.args:
            if head in self.definitions:
                try: goals = self.definitions.unfold(head)
                except Contradiction: goals = [FAIL]
        for g in goals:
            if subst(g) not in chart: yield Rule(g, *body)


def _flat(x):
    "Is `x` of the form f(X1,...,Xn), with distinct variables?"
    xs = [snap(a) for a in x.args]
    return all(isinstance(a, Var) for a in xs) and len(set(xs)) == len(xs)


def _instances(pattern, terms):
    "The substitutions that turn each argument of `pattern` into one of `terms`."
    todo = [Subst()]
    for a in pattern.args:
        todo = [s1 for s in todo for t in terms for s1 in [s.copy().cover(a, t)] if s1 is not Subst.FAIL]
    return todo
