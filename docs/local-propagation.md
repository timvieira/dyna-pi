# Local constraint propagation, and what the type analysis does with it

The type analysis needs to know what follows from a set of constraints. For example, $\mathit{ks}(Xs)$ says that $Xs$ is
a list of $k$s:

```
ks([]).
ks([X|Xs]) :- k(X), ks(Xs).
```

We want to use this rule in both directions. Read from left to right, it takes a list apart. Read from right to left, it
builds one. But building never ends: from `k(X)` and `ks(Xs)` it concludes `ks([X|Xs])`, then `ks([X,X|Xs])`, and so on.

**We build a fact about a compound term only if that term already occurs in the problem.** This note proves that the result
is always correct, that propagation stops, and that nothing is lost if a finite check on the rules succeeds. The type
operations (subtype, merge, truncate, disjoint cover) are then exact in the sense of section 4.

| Code | Claim |
|---|---|
| `ConstraintPropagation.__call__` | Theorem 1 (sound), Theorem 2 (stops) |
| `ConstraintPropagation.overlaps` | Theorem 3 (nothing is lost) |
| `Rewrites.covers` | Proposition 5 |
| `Rewrites.pull` | Lemma 6 |
| `Rewrites.anti_unifier` | Theorem 7 |
| `Rewrites.disjoin` | Theorem 8 |
| `truncate_term`, `TypeAnalyzer._relax` | Proposition 9 |

[`type-analysis/local-type-analysis.pdf`](type-analysis/local-type-analysis.pdf) presents the method as a paper, with examples and related
work, and [`type-analysis/type-variations.pdf`](type-analysis/type-variations.pdf) shows the inferred types of 16 programs under 91 variations of their input types.
The paper describes a prototype with a smaller rule format. This note is about the code in this repository.

## 1. How to use it

```python
program.type_analysis(input_type,
    rewrites = """
        k(s).  n(0).
        $fail :- k(X), n(X).
        (I < K) :- (I < J), (J < K).
        Y=Y1 :- word(X,Y), word(X,Y1).
    """,
    definitions = """
        ks([]).
        ks([X|Xs]) :- k(X), ks(Xs).
    """)
```

- `rewrites` holds **one-way rules**. The head is a constraint, an equation, or `$fail`.
- `definitions` says what a relation means, for *every* argument. Each rule is a **case**. If no case can match, the
  constraint is false: `ks(0)` is a contradiction. So a definition must list all cases.

A definition is rejected (`ValueError`) if two of its cases overlap, if a case has a local variable, if its body has something
that is not a constraint, or if its body has a compound term with variables that the head does not have.

If you do not want to say that the list of cases is complete, write one-way rules in both directions instead:

```
k(X) :- ks([X|Xs]).
ks(Xs) :- ks([X|Xs]).
ks([X|Xs]) :- k(X), ks(Xs).      % only used for lists that occur
```

To ask whether a set of rules can miss something, call `ConstraintPropagation(rules, definitions=...).overlaps()`. It returns
the rules to add, and the rules whose form it does not support. The analysis does not call it by itself.

**Changed behavior.** `ks` and `ws` used to have a hidden meaning: the code knew that they were lists. Now they mean what
the rules say. Analyses that relied on it have to state it, as above.

## 2. Propagation is correct, and it stops

**Terms.** $T$ is the set of terms that *occur*: all arguments of constraints, the terms passed to `terms=` (for a simple
type, the arguments of its head), the variable-free terms in the rules, and all subterms of these.

**Meaning.** A *model* says which ground constraints are true. Every one-way rule holds in it, no `$fail` is derived, and equations
and builtins have their usual meaning. For a relation with a definition, a ground constraint is true if and only if it matches a
case whose body is true. A *solution* of a set of constraints is a model with values for the variables
that make all of them true.

**The steps.** The chart $C$ starts with the given constraints. The steps are:

1. *One-way rule.* If the body matches constraints in $C$, add the head. If the head has a compound argument, that argument must be in $T$.
   Variables that are only in the head get new names.
2. *Take apart.* If $c \in C$ is an instance of the head of a case, add the body. If no case unifies with $c$, fail.
3. *Build.* If the head of an instance of a case has its arguments in $T$, and its body is in $C$ or consists of builtins that evaluate to
   true, add the head.
4. *Equation.* Replace $f(\bar s)=f(\bar t)$ by the equations between the arguments. For $X=t$, substitute $t$ for $X$ everywhere. Fail
   on two different constructors, and if $X$ is inside of $t$.
5. *Builtin.* Evaluate a builtin whose inputs are known. It has at most one answer. Fail if it has none.

**Theorem 1 (sound).** No step changes the set of solutions, apart from the values of new variables. If propagation fails, there is no
solution.

*Proof.* Take a solution of $C$. (1) The rule holds in every model, so the head is true, for some values of its new variables.
(2) $c$ is an instance $h\sigma$ of the head of a case. The cases do not overlap, so for every value of the variables this is the only case
that matches. Then the body is true, by the definition of a model. If no case unifies with $c$, then no value of $c$ matches a
case, so $c$ is false. (3) The same equivalence, from right to left. (4) Terms are finite trees, so constructors are injective and
different, and $X = t$ has no solution if $X$ is a proper subterm of $t$. (5) By the meaning of the builtin.
In the other direction, a step only adds constraints, or replaces equals by equals, so it adds no solutions. $\square$

This holds for all rules, whatever `overlaps` says.

**Theorem 2 (stops).** Suppose that every variable in the head of a one-way rule is also in its body, and that no one-way rule concludes
a builtin with a compound argument. Suppose also that no case has a builtin with a compound argument in its body. Then propagation stops.

*Proof.* Step 4 with $X=t$ removes the variable $X$, and no step makes new variables. A builtin
that binds something also removes a variable. So there are finitely many of these steps. Between two of them $T$ does not grow. To see this, look at the
arguments of what each step adds. In step 1, a variable is bound to a subterm of an argument in $C$, a term without variables is in $T$ from
the start, and a compound argument has to be in $T$. In step 2, a compound argument with variables is a subterm of the head, because other definitions are rejected. In step 3 the arguments are in $T$.
So all constraints are made from finitely many relations and terms, and each is added once. $\square$

With fixed rules and no equations, there are at most $\sum_c |T|^{\mathrm{arity}(c)}$ constraints, summed over the relations.

## 3. When nothing is lost

Propagation with $T$ can miss a conclusion that needs a detour through a term outside of $T$.

```
definitions:   ks([]).   ks([X|Xs]) :- k(X), ks(Xs).   n([]).   n([X|Xs]) :- z(X).
rule:          n(X) :- ks(X).
```

From `k(X)` and `ks(Xs)`, build `ks([X|Xs])`, conclude `n([X|Xs])`, and take it apart: `z(X)`. But the list need not occur.
`overlaps` finds this, and reports the shortcut `z(X) :- k(X), ks(Xs)`. If we add it, nothing is lost.

Write $\mathrm{cl}_T(C)$ for the result of propagation with the terms $T$, and $\mathrm{cl}_\infty(C)$ for the union over all larger finite sets of terms. We say
that $c$ *follows* from $C$ if $c \in \mathrm{cl}_\infty(C)$. We compare constraints after solving the equations.

**Supported rules.** `overlaps` returns a rule in `unknown` unless it has one of these forms.

- A case $p(k)$ for a constant $k$, or $p(f(X_1,\ldots,X_n))$ with different variables, whose body has no compound arguments and no builtins.
- A one-way rule whose head has only variables and constants, and only variables of the body. The head may be an equation, `$fail`, or a comparison, but
  not `is`. Its subgoals have only variables and constants, or their relation has no definition and no rule concludes anything that unifies with them.
  (Such a subgoal can only match what was given.) No subgoal is `is`.

**The check.** Take a one-way rule, a nonempty set of its variables, and a constructor $f$. Replace these variables by a new term $w=f(Y_1,\ldots,Y_n)$. If
a subgoal that mentions $w$ is not of the form $p(w)$ with a case for $f$, nobody can derive it, and we are done. Otherwise replace each of these
subgoals by the body of its case. Let $P$ be the result, and $T_P$ its terms with $Y_1,\ldots,Y_n$. The overlap is *joinable* if $\mathrm{cl}_{T_P}(P)$ fails, or

- the head does not mention $w$, and it is in $\mathrm{cl}_{T_P}(P)$ (if it is an equation: both sides are the same after solving); or
- the head is the equation $w=w$; or
- the head is $q(w)$, and the body of the case of $q$ for $f$ is in $\mathrm{cl}_{T_P}(P)$. If $q$ has a definition but no case for $f$, the head counts as `$fail`.

Everything else is reported in `missing`.

**Theorem 3 (nothing is lost).** Suppose that `overlaps` returns two empty lists. Let $L = \mathrm{cl}_T(C)$ not fail. Then $\mathrm{cl}_\infty(C)$ does not fail,
it has the same constraints over $T$, and it has the same solution of the equations.

*Proof.* A derivation uses finitely many terms. Add them to $T$ one at a time, smaller terms first. So it is enough to add one term $w \notin T$ whose arguments are in $T$.
If $w$ is a constant, no rule mentions it, since the constants of the rules are in $T$. Let $w=f(w_1,\ldots,w_n)$, and

$$M = L \cup \{\,p(w) : p \text{ has a case for } f \text{ whose body, at } w_1,\ldots,w_n, \text{ is in } L\,\}.$$

$M$ agrees with $L$ on $T$. We show that no step adds anything to $M$, and that no step fails.

*Take apart, build.* For $p(w)$, this is the definition of $M$. The body mentions only the $w_i$ and constants, so it is about $T$. The bodies have no builtins, so nothing new is
evaluated. For the other terms, both the head and the body are about $T$, and $L$ is closed.

*One-way rule.* If the matched constraints are all in $L$, so is the head. Otherwise some variables are bound to $w$. The matched constraints that mention $w$ are of the form $p(w)$, with a
case for $f$. (A subgoal with a compound argument matches only given constraints. Then all of its subterms are in $T$, and $w$ is not among them.) So this is an instance $\sigma$ of an
overlap, and all of $P\sigma$ is in $L$. Every derivation from $P$ over $T_P$ is, after applying $\sigma$, a derivation from $P\sigma$ over $T$. So:
if $\mathrm{cl}_{T_P}(P)$ failed, $L$ would fail, a contradiction. If the head does not mention $w$, it is in $L$. If it is an equation, both
sides are already equal in $L$. If it is $q(w)$, the body of its case is in $L$, so $q(w)\in M$.

*Equations and builtins.* There are no new ones. $\square$

If a rule in `missing` does not mention $w$, the loss is real: take $C=P$ and $T=T_P$. If it mentions $w$, the report is conservative, and may be harmless.

**Lemma 4 (build-up).** Under the same condition, $c$ follows from $C$ if and only if $c\in L$, or $c=p(t)$ where $t\notin T$ is compound, and $p$ has a case for $t$
whose whole body follows from $C$.

*Proof.* Each step in the proof of Theorem 3 adds only constraints of the second kind. $\square$

**What "follows" means.** It means that the rules derive it, in some number of steps. It does not mean "true in every model". If `p` is defined by the single
case `p(a).`, then `p(X)` is only true for $X=a$. We do not conclude that, because it takes a case split. So Theorem 3 says that restricting ourselves to $T$ loses nothing, not that
the rules are strong enough.

## 4. Operations on simple types

A simple type is a rule $h \mathbin{:-} B$. It is *relaxed* if its constraints mention only variables of $h$. In this section `overlaps` returns two empty lists, the simple types do not fail,
and **variable-free constraints are kept**. (The code drops them; see the end of the section.)

We write $s \sqsubseteq t$ if there is a substitution $\theta$ with $\mathrm{head}(t)\theta = \mathrm{head}(s)$ such that every constraint in the body of $t\theta$ follows from $s$. By Theorem 1, every item of $s$ is then an
item of $t$. The relation is transitive, because derivations can be instantiated. *Least* means least in this order. We assume that the equations in $s$ have been solved.

**Proposition 5 (`covers`).** For relaxed $t$, `covers(t, s)` returns true if and only if $s$ fails or $s\sqsubseteq t$.

*Proof.* $\theta$ is unique, since all variables of $t$ are in its head. The code computes the closure $S$ of $s$. If the constraints of $t\theta$ are in $S$, the answer is yes. Otherwise it adds them to $S$, and
propagates; call the result $S'$. The answer is yes if $S'$ says nothing about its terms $T'$ that $\mathrm{cl}_{T'}(s)$ does not say, and equates no variables of $s$. If every constraint of $t\theta$ follows from $s$, then by Theorem 3 all
of them are in $\mathrm{cl}_{T'}(s)$, so $S'=\mathrm{cl}_{T'}(s)$. Conversely, the constraints of $t\theta$ are in $S'$. $\square$

**One operation: `pull`.** Let $h$ be a new head, and let $\sigma_1,\ldots,\sigma_m$ be substitutions with $h\sigma_i = \mathrm{head}(s_i)$. `pull` returns

$$h \mathbin{:-} \{\, c : \mathrm{vars}(c)\subseteq \mathrm{vars}(h),\ c\sigma_i \in \mathrm{cl}(s_i) \text{ for all } i \,\}.$$

**Lemma 6 (pull-back).** If $\mathrm{vars}(c)\subseteq\mathrm{vars}(h)$ and $c\sigma_i$ follows from $s_i$ for all $i$, then $c$ follows from the result of `pull`.

*Proof.* By induction on the size of $c$. If $c\sigma_i\in\mathrm{cl}(s_i)$ for all $i$, then $c$ is in the result. Otherwise, by Lemma 4, some $c\sigma_i$ is $p(w)$ with a definition, where $w$ does not occur in $s_i$. Then $c=p(x)$. If $x$ were a
variable, it would be in $h$, and $w$ would occur in the head of $s_i$. So $x$ is compound, $p$ has a case for it, and for each $j$ the body at $x\sigma_j$ follows from $s_j$, by taking $c\sigma_j$ apart. The constraints in the body
are smaller, so they follow from the result of `pull`. Build $c$ from them. $\square$

**Theorem 7 (`anti_unifier`).** The result is the least relaxed type above both arguments.

*Proof.* `generalizer` returns the most specific generalization $h$ of the two heads, with one variable for each pair of subterms that differ, and the substitutions $\sigma,\tau$ back to them. The result is above both. Let $u$ be another
such type, with substitutions $\theta_1$, $\theta_2$. Let $\theta$ map each variable $V$ of $u$ to the generalization of $V\theta_1$ and $V\theta_2$, with the same table of pairs. Then $\mathrm{head}(u)\theta=h$, $\theta\sigma=\theta_1$ and $\theta\tau=\theta_2$. For each
constraint $c$ of $u$, $c\theta\sigma$ and $c\theta\tau$ follow from the two arguments. By Lemma 6, $c\theta$ follows from the result. $\square$

`simplify` then leaves out constraints that the others imply in one step, one at a time. This does not change what follows.

**Theorem 8 (`disjoin`).** The result does not depend on the order of the merges, up to equivalence. It is the finest set of relaxed types that covers the input and whose members do not overlap.

*Proof.* Let $U$ be another such set. Each type in the loop stays below a member of $U$: if $s\sqsubseteq u$ and $t\sqsubseteq u'$, and $s$ and $t$ overlap, then $u$ and $u'$ overlap, so $u=u'$, and the merged type is below $u$ by Theorem 7. So the result is below $U$. Two results are below
each other, and their members do not overlap, so they match one to one. It ends, because each merge removes a type. $\square$

**Proposition 9 (truncation).** Cut the head of $s$ at some depth, with one variable for equal subterms. Let $h$ be the new head and $\sigma$ the substitution back. `pull` returns the least relaxed type above $s$ with head $h$.

*Proof.* If $u$ has head $h$ and is above $s$, the substitution is $\sigma$. Apply Lemma 6 to each constraint of $u$. $\square$

So a cut forgets the shape of a term, but not what we know about it: a long list of `k`s becomes `ks(Xs)`, and not just any term.

**The type analysis.** Each step replaces types by types above them, so the analysis stays sound. It stops with a depth limit: the depth of the heads and of the constraints is bounded, and there are finitely many constants, except those that arithmetic makes.
Those are cut, too, at the depth limit. (`X is Y+1` can still produce values above the limit, as before.)

**Where the code gives up precision.** It drops variable-free constraints, such as `p(a)`, from the types. So "least" is only true up to such constraints: from `h(a) :- p(a)` we keep `h(a)`, which is not below `h(X) :- p(X)`. Keeping them gives a separate type for
each combination, and one of the benchmarks did not finish. It also drops constraints that are more than one level deeper than the depth limit, and `$bound` and `$free` when it merges.
All of this is sound.

## 5. Limitations

- **The rules are all that we know.** There is no arithmetic beyond evaluation: nothing says that there is no integer between $I$ and $I+1$.
- **No case splits.** `p(X)` with the single case `p(a)` does not give $X=a$. If a case might match, but only for some values, we wait.
- **No induction.** If `js` and `ks` have the same definition, we do not see that they are equal.
- **`overlaps` supports definitions with one argument, one constructor deep, and without builtins.** Others are fine to use, and correct, but we do not know whether something is missed. The same holds for one-way rules that build, and for
  the usual pair `k(X) :- ks([X|Xs])` and `ks(Xs) :- ks([X|Xs])`: the second concludes something that matches the subgoals. Write a definition instead.
- **Adding the reported rules may not end.** It is like completing a rewriting system.
- **Theorem 2 has conditions.** A rule such as `e(X,Y) :- p(X)`, with a new variable, or `(X < Y+1) :- (X < Y)`, can run forever.
  So can a case with `X < Y+1` in its body. We do not reject them.
- **Constraints on local variables.** `covers` treats local variables of the larger type as constants, so it can say no when the answer is yes. The type analysis has no such types.
- **`$free` is not covered by the proofs.** `$free(X)` says that nothing else mentions $X$. That is a statement about the whole simple type, and not a constraint on a term, so sections 2 to 4 do
  not apply to it. `covers` and `intersect` check it separately (`Rewrites._stays_free`).
- **The depth limit is still a heuristic.** `dop` (parse trees, depth 5) and `binomial` (arithmetic) took more than our time limit, before and after this change.
- **Comparing a number with a symbol**, as in `0 < s`, raises a `TypeError`, as before.

## 6. Evidence

The proofs are by hand, and nobody has checked them by machine. So we also tested the claims.

- **Random rule sets, against a brute-force reference** that tries every rule on every term of a larger set, and shares only the matching of terms with this code. 24,000 rule sets and 72,000 problems. Nothing wrong was concluded. For the 17,575 rule sets
  that `overlaps` accepts, nothing was missed. All 1,816 reported losses that we could test were real.
- **Random simple types**, against the same reference: `covers`, `intersect`, truncation, `anti_unifier`, and `disjoin`. 10,000 rounds, with about 22,300 random upper bounds for merged types. Whenever something was lost, a variable-free constraint was the reason.
- **Real programs, against the previous implementation.** 830 runs: benchmarks with generated, inferred, and hand-written types, at several depths. Both finish 820, and the same 10 time out. The new types are sharper in 222, and
  never less precise. The total time went from 34.0 to 20.8 seconds.
- **Builtins in definitions.** On random problems, every solution over small numbers is a solution of the result (`test_random_builtins`).
- **Derived items.** We ran 294 of these analyses on random facts of the right types. All 277,798 derived items were in the inferred types.
- **Broken on purpose.** We made 28 changes that break the code, one at a time. The tests in this repository notice all of them.

`test/test_local_propagation.py` has a small version of the random tests.

Writing the proof of Theorem 3 also found a mistake: `overlaps` used to accept definitions with builtins in the body, and there something can be lost. The random tests had no such definitions.
For the same reason they missed a second mistake, which an automated review found: if the body of a case had a false builtin, step 3 failed, instead of not building anything. Now it is fixed, and `test_random_builtins` finds it.

**A bug that this fixed.** Before, two compound terms could not be equal unless they were identical. With the rule `Y=Y1 :- e(X,Y), e(X,Y1)`, the constraints `e(X,f(A)), e(X,f(B))` were a contradiction, although $A=B$ solves them. So
the type analysis could say that a goal is impossible when it is not (`test_functional_dependency_on_compound_terms`).
