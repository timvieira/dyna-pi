# `$dom`: no variable disappears from a rule

A rule is a sum over its variables. If a step removes the last mention of a variable, the sum over it
goes too, and nothing in the rule shows that it was there.

```
goal += f(A,B).
f(X,X) += w(1).          % one contribution for every value of X
```

Unfolding `f(A,B)` must not give `goal += w(1)`. It gives

```
goal += w(1) * $dom(X).
```

where `$dom(X)` is the relation that is 1 for every value. One function, `sum_over` in `dyna/dom.py`,
writes it. A step that makes a rule out of others uses `r.derive(head, *body, using=[s])`. This calls
`sum_over` with all variables of `r` and `s`.

This note proves that each of these steps is correct. Section 10 lists what is assumed or not covered.

| Code | Claim |
|---|---|
| `sum_over` | Lemma 1 |
| `tidy_dom` (the parser) | Lemma 2 |
| `is_tidy` (checked for every transformed program) | Lemma 5 |
| `evaluate_dom`, `constant_folding` | Lemma 3 |
| `Unfold`, `Program.__setitem__` (rule elimination) | Theorem 1 |
| `snap_unifications`, `run_builtins` | Theorem 2 |
| `Fold` | Theorem 3 |
| `Abbreviate` | Theorem 4 |
| `Solver`, `solver2.Solver` | Theorem 5 |

## 1. Meaning

- $U$ is the set of ground terms. It is countably infinite.
- The semiring is commutative and has countable sums. These do not depend on the order or the grouping,
  $\otimes$ distributes over them, and $0 \otimes x = 0$ for every $x$. The order $x \le x \oplus y$ is a
  partial order, and every operation is monotone and continuous in it. Nonnegative reals with $\infty$,
  Booleans, max-times and max-plus are of this kind, with $0 \cdot \infty = 0$.
  This is what *ω-continuous* means (`Semiring.omega_continuous`). The nonnegative numbers are `NonNeg`. The
  default, `Float`, is the real numbers. They are not ω-continuous, so there the claims below hold only if all sums converge
  absolutely.
- $m = \bigoplus_{n \in \mathbb{N}} 1$. This is `Semiring.multiple(inf)`: $\infty$ for numbers, and 1 if
  $\oplus$ is idempotent.
- A **valuation** $v$ gives each ground item a value. Input relations and built-ins have fixed values.
  Constants stand for themselves, and $v(\texttt{\$dom}(u)) = 1$ for every $u \in U$.

Let $r = (h \mathrel{\oplus}= b_1 \cdots b_k)$ be a rule, and let $W$ be a finite set of variables that
includes those of $r$. The **contribution of $r$ to the item $a$, summed over $W$**, is

$$[\![r]\!]_W(v)(a) \;=\; \bigoplus_{\substack{\gamma : W \to U \\ h\gamma = a}} \; v(b_1\gamma) \otimes \cdots \otimes v(b_k\gamma).$$

The contribution of $r$ as a rule of a program is $[\![r]\!](v) = [\![r]\!]_{\mathrm{vars}(r)}(v)$. A
program $P$ defines the operator $T_P(v) = \bigoplus_{r \in P} [\![r]\!](v)$, and its meaning is the least
fixpoint of $T_P$, which is the limit of $T_P^n(0)$.

A step is wrong if it writes a rule with fewer variables than the set that it should sum over.

## 2. Writing `$dom`

`sum_over(V, h, B)` returns the rule $h \mathrel{\oplus}= B \otimes \bigotimes_{x \in L} \texttt{\$dom}(x)$,
where $L = \mathrm{vars}(V) \setminus \mathrm{vars}(h, B)$. It only adds factors.

**Lemma 1.** Let $W = \mathrm{vars}(V) \cup \mathrm{vars}(h,B)$. Then
$[\![\texttt{sum\_over}(V,h,B)]\!] = [\![h \mathrel{\oplus}= B]\!]_W$.

*Proof.* The variables of the new rule are $\mathrm{vars}(h,B) \cup L = W$. So both sides sum over the same
$\gamma$. The factors that were added are 1. $\square$

So whoever builds a rule only has to know the right set $W$. This is what the theorems below establish.

## 3. The laws

**Lemma 2.** If two rules have the same head, the same factors other than `$dom` (in any order), and the
same set of variables, then their contributions are the same for every $v$.

*Proof.* They sum over the same $\gamma$. The terms differ only in the order and in factors that are 1.
$\square$

This gives three laws. In each, both sides have the same variables:

1. $\texttt{\$dom}(X) \otimes B = B$ if $X$ occurs elsewhere in the rule, in the head or in $B$.
2. $\texttt{\$dom}(X) \otimes \texttt{\$dom}(X) = \texttt{\$dom}(X)$.
3. $\texttt{\$dom}(g(t_1, \dots, t_n)) = \texttt{\$dom}(t_1) \otimes \cdots \otimes \texttt{\$dom}(t_n)$. For a ground term this is 1.

A rule is **tidy** if every `$dom` factor in it is $\texttt{\$dom}(x)$ for a variable $x$ that occurs nowhere
else in the rule. `tidy_dom` makes a rule tidy. It keeps the other factors in order and adds one
$\texttt{\$dom}(x)$ for each variable $x$ of the old `$dom` factors that nothing else mentions. This does not
change the set of variables, so by Lemma 2 it does not change the contributions.

The tidy form is determined by the head, the other factors and the set of variables. So two tidy rules that
agree up to laws 1 to 3 are equal up to order and names, and the ordinary comparison `Rule.same` finds that. If
`same` says that two rules are equal, their contributions are the same: a renaming only relabels the $\gamma$.

Only the parser calls `tidy_dom`. Lemma 5 in Section 6 shows that nobody else has to.

**Lemma 3 (law 4).** Suppose the tidy rule is $h \mathrel{\oplus}= B \otimes \bigotimes_{x \in L} \texttt{\$dom}(x)$,
with $L \neq \emptyset$. Then its contributions are those of $h \mathrel{\oplus}= B$, times $m$.

*Proof.* The variables in $L$ occur in neither $h$ nor $B$. So each $\gamma$ splits into $\gamma'$ on
$\mathrm{vars}(h,B)$ and any $\lambda : L \to U$, and the condition and the term depend on $\gamma'$ only. The
sum over $\lambda$ is $\bigoplus_{U^L} 1$. The set $U^L$ is countably infinite, so this is $m$. Distribute.
$\square$

`evaluate_dom` applies this law. `constant_folding` does so only if no subgoal is left. The law would hold in
the other cases too, but some semirings have no $m$, such as polynomials with finitely many terms. The other laws
hold there too, so transformations of rules with subgoals never ask for $m$.

## 4. Unification

**Lemma 4.** Let $s, t$ be terms, and let $V$ be a finite set of variables with $\mathrm{vars}(s,t) \subseteq V$.
If $s$ and $t$ do not unify, no $\gamma: V \to U$ has $s\gamma = t\gamma$. Otherwise let $\theta$ be an
idempotent most general unifier that introduces no new variables, and let $V' = \mathrm{vars}(V\theta)$. Then
$\delta \mapsto (\theta\delta)|_V$ is a bijection from the maps $V' \to U$ to
$\{\gamma : V \to U \mid s\gamma = t\gamma\}$.

*Proof.* A $\gamma$ with $s\gamma = t\gamma$ is a unifier, which gives the first claim. For the second:

- *Into:* $s\theta\delta = t\theta\delta$, because $s\theta = t\theta$.
- *Onto:* $\theta$ is most general and idempotent, so $\gamma = \theta\gamma$ on $V$. Take $\delta = \gamma|_{V'}$.
  This is defined, since $V' \subseteq V$.
- *One-to-one:* $\theta$ is idempotent, so it fixes each $x \in V'$, and $x\theta\delta = x\delta$. So
  $\delta$ can be read off from $\theta\delta$. $\square$

`unify` binds variables in place, and it does the occurs check. After it, `term_vars(V)` computes
$\mathrm{vars}(V\theta)$. That is why `sum_over` looks up its variables after the bindings.

## 5. Unfolding

Let $r = (h \mathrel{\oplus}= A \otimes g \otimes C)$, and let $D$ be a set of rules $s = (h_s \mathrel{\oplus}= B_s)$
with fresh variables. For each $s$ whose head unifies with $g$, with $\theta$ as in Lemma 4, `Unfold` writes

$$r_s = \texttt{sum\_over}\big(\{r, s\}\theta,\; h\theta,\; (A \otimes B_s \otimes C)\theta\big).$$

**Theorem 1.** Let $v'$ be the valuation $v'(a) = \bigoplus_{s \in D} [\![s]\!](v)(a)$. Write $F(v, v')$ for the
contributions of $r$ when $g$ is read from $v'$ and the other subgoals from $v$. Then for every $v$,

$$F(v, v') = \bigoplus_{s} [\![r_s]\!](v).$$

*Proof.* Insert the definition of $v'$ and distribute. The contribution to the item $a$ is a sum over $s$ and over pairs
$(\gamma, \delta)$ of a $\gamma$ on $\mathrm{vars}(r)$ and a $\delta$ on $\mathrm{vars}(s)$ with $h\gamma = a$
and $h_s\delta = g\gamma$. The two sets of variables are disjoint, so a pair is one map on
$V = \mathrm{vars}(r) \cup \mathrm{vars}(s)$. By Lemma 4, applied to $h_s$ and $g$, these are in bijection
with the maps on $\mathrm{vars}(V\theta)$, and the terms of the sum are the same. So the sum for $s$ is
$[\![h\theta \mathrel{\oplus}= (A \otimes B_s \otimes C)\theta]\!]_{\mathrm{vars}(V\theta)}$. By Lemma 1, this
is $[\![r_s]\!]$. $\square$

**Corollary 1.** Unfolding against the program itself does not change its meaning.

*Proof.* Let $T$ and $T'$ be the operators before and after. Let $F(v, v')$ now include the other rules of the
program, which read $v$. Then $T(v) = F(v, v)$. By Theorem 1, $T'(v) = F(v, T(v))$ for every $v$.

- Let $v$ be the least fixpoint of $T$. Then $T'(v) = F(v, v) = v$. So the least fixpoint of $T'$ is at most $v$.
- Let $v_n = T^n(0)$ and $v'_n = T'^n(0)$. We show $v_n \le v'_n$ by induction. The $v_n$ increase, so
  $v_n \le T(v_n)$, and
  $v'_{n+1} = T'(v'_n) \ge T'(v_n) = F(v_n, T(v_n)) \ge F(v_n, v_n) = v_{n+1}$.
  So the least fixpoint of $T'$ is at least $v$. $\square$

**Remark.** After unification, $g\theta = h_s\theta$. So a variable of $r$ that is lost was in $g$, and a variable of $s$
that is lost was in $h_s$, and these are the same variables. Passing only $r$, or only $s$, gives the same
rule. `Program.__setitem__` uses this: it passes the variables of the head and of the query, and the query's
answers bring in definitions. For several subgoals, apply Theorem 1 once for each.

## 6. Equations and built-ins

`snap_unifications` turns $h \mathrel{\oplus}= (s = t) \otimes B$ into
$\texttt{sum\_over}(r\theta, h\theta, B\theta)$, or into nothing if $s$ and $t$ do not unify.

**Theorem 2.** This does not change the contributions, for any $v$.

*Proof.* A $\gamma$ with $s\gamma \neq t\gamma$ contributes 0, and in the others the factor is 1. Apply Lemma 4
to the others with $V = \mathrm{vars}(r)$, and then Lemma 1. $\square$

`run_builtins` does the same for other built-ins. A built-in $b$ either stays in the rule or is replaced by
answers. An answer is a substitution $\theta$ and a value. The proof carries over if every $\gamma$ with
$v(b\gamma) \neq 0$ is of the form $\theta\delta$ for exactly one answer and one $\delta$, with that value. This is
the meaning of a correct built-in. For `$dom(t)` the only answer is the empty substitution with the value 1.

### Tidy rules stay tidy

**Lemma 5.** If the rules that a step starts from are tidy, so are the rules that it writes. This holds for
unfolding, equations and built-ins, folding, `hook`, `slash`, `lct`, `linearize`,
`normalize_unification2`, `constant_folding` and `Abbreviate`.

*Proof.* Let $\texttt{\$dom}(z)$ be in a tidy rule $r$. Then $z$ is not in the head of $r$, and in no other factor.

- *Nothing binds $z$.* A step unifies a subgoal of $r$ with the head of a rule, or the two sides of an equation, or
  it matches subgoals. None of these terms mentions $z$, unless the step uses $\texttt{\$dom}(z)$ itself. The rules were
  renamed apart, so $z$ is not in the other rule. Hence the unifier neither gives $z$ a value nor puts $z$ into the value of
  another variable.
- *Nothing mentions $z$ later.* The other factors of the new rule are factors of the old rules after the
  unifier, or new terms made of the variables of such factors. If the step uses $\texttt{\$dom}(z)$ itself, that factor
  goes away. In `Unfold` it is replaced by 1. In a fold, or in a definition made by `hook`, it matches a
  $\texttt{\$dom}(z')$ of the definition. The definition is tidy, so $z'$ is not in its head, and the new subgoal does not mention $z$.
- *What `sum_over` adds is tidy.* It adds $\texttt{\$dom}(x)$ once for each variable $x$ that the head and the body do
  not mention.

`constant_folding` only combines constants, or replaces all `$dom` factors. $\square$

`TransformedProgram` asserts this. If it failed, no value would be wrong, since Lemmas 1 to 3 do not need tidy rules.
Two equal rules might not compare as equal, and then a valid fold would be refused.

## 7. Folding

A fold replaces the rules $S$ by one rule $u = (A \mathrel{\oplus}= f(\bar s) \otimes R)$, given a set $D$ of
rules that defines $f$. dyna-pi checks that unfolding $u$ against $D$ gives $S$ back (`partially_safe`).

**Theorem 3.** If the check succeeds, then $u$ and $S$ have the same contributions for every $v$ with
$v(f(\bar a)) = \bigoplus_{s \in D} [\![s]\!](v)(f(\bar a))$.

*Proof.* By Theorem 1, $[\![u]\!](v)$ is the sum of the contributions of the unfolded rules. The check compares
these with $S$ by `==`. Rules that are equal up to order and names have the same contributions. $\square$

So a solution of the old program is a solution of the new one. That it is still the *least* one is a separate
question, which dyna-pi answers with its size measure (`safe_by_smt`). `$dom` is a built-in and has size 0
there, like a constant. So the measure sees what it saw when the factor was $\infty$.

Matching a definition with a rule (`open_folds_by`) treats `$dom` like any other subgoal. It only proposes
folds. A wrong proposal fails the check.

## 8. Abbreviation

`Abbreviate` splits a relation by type and drops the arguments that are free. This needs more than the
sections above, because a head loses arguments.

**Setting.** The type analysis gives a list of types. Type $i$ is a term $q_i$ with constraints on its variables. These
are the kept ones $K_i$ and the free ones $Z_i$. Type $i$ gets a new relation $n_i(K_i)$. Equations in the rules are
solved first (Theorem 2).

Take a rule $r$ with head $h$ and subgoals $b_1, \dots, b_k$, and one type $t_j$ for each subgoal. Let $\theta$ be the
unifier of the $b_j$ with the heads $q_{t_j}$. The code skips the choice $(t_1, \dots, t_k)$ if there is no unifier, or if
the constraints contradict each other. Otherwise it **picks one type** $i$ for the head and writes the rule

$$\texttt{sum\_over}\Big(W \setminus \mathrm{vars}(h\theta),\;\; n_i(K_i\rho),\;\; \bigotimes_j n_{t_j}(K_{t_j}\rho_j)\Big),
\qquad W = \mathrm{vars}(r\theta), \quad h\theta = q_i\rho, \quad b_j\theta = q_{t_j}\rho_j .$$

**What the code checks.** If a check fails, the step refuses.

- **(C1)** The type $i$ *covers* the head: $h\theta$ is an instance of $q_i$, and the constraints of the $t_j$ imply the
  constraints of $i$ other than `$free` and `$bound` (`__head_types`).
- **(C2)** The terms $Z_i\rho$ are distinct variables, and the new rule mentions none of them (`__check_dropped`).
- **(C3)** No two types of an input relation have a ground item in common, and no constraint of an input type mentions
  a free argument (`__check_separate`, and an assertion for each input).

**What it takes from the user.** The input types are true: every fact of an input has one of the types, and has the same value for every value
of an argument that its type calls free. The rewrite rules that the user gives are true.

**Lemma 6.** The constraints that propagation adds follow from those it is given. If it reports a contradiction, they cannot all
hold.

*Proof.* Each step adds a consequence. It applies a rewrite rule, which is true by assumption. Or it replaces equals by equals. Or it evaluates a
built-in, which is done only once the built-in is ground. Or it uses that the parts of a ground term are ground. $\square$

**Lemma 7.** The types split every value: there are values $v(a[i])$ with $v(a) = \bigoplus_i v(a[i])$, where $v(a[i])$ sums over
the derivations of $a$ that have type $i$, and
$$v(a[i]) \;=\; \bigoplus_{\substack{(r, t_1, \dots, t_k) \\ \text{that picks } i}} \; \bigoplus_{\substack{\gamma : W \to U \\ h\theta\gamma = a}} \; \bigotimes_j v\big((b_j\theta\gamma)[t_j]\big).$$

*Proof.* Give each derivation one type, by induction on its size. A fact of an input has exactly one type: at least one by assumption, and at most
one by C3. Now take a derivation that uses rule $r$ at its root, with the derivations of $b_1\gamma, \dots, b_k\gamma$ below, whose types are $t_1, \dots, t_k$.
Its type is the one that the code picks for $(r, t_1, \dots, t_k)$. We have to show that this choice is not skipped. For that we carry along
that *an item with a derivation of type $i$ is an instance of $q_i$ and satisfies the constraints of $i$* other than `$free` and `$bound`.

- By induction $b_j\gamma$ is an instance of $q_{t_j}$ for each $j$. So the unifier $\theta$ exists, and $\gamma$ factors through it (Lemma 4).
- By induction all constraints of the $t_j$ hold. So by Lemma 6 there is no contradiction.
- By C1 the head $h\gamma$ is an instance of $q_i$, and satisfies the constraints of $i$.

So each derivation has exactly one type. The equation groups the derivations of type $i$ by their rule and the types below. Lemma 4 turns the sum
over $\gamma$ on $\mathrm{vars}(r)$ into the one over $\gamma$ on $W$. $\square$

It does not matter which covering type is picked, or whether the types overlap. It does not matter either whether an argument that the
analysis calls free or bound really is. Those claims only suggest what to drop, and C2 checks whether that is right.

**Theorem 4.** For every type $i$ and every $\sigma : \mathrm{vars}(q_i) \to U$,
$$v\big((q_i\sigma)[i]\big) = v\big(n_i(K_i\sigma)\big).$$
In particular, the value does not depend on the free arguments. The recovery rules $q_i \mathrel{\oplus}= n_i(K_i)$
then give back every relation, by Lemma 7.

*Proof.* By induction on $n$, for the $n$-th iterates of the equations in Lemma 7 and of the new program. At $n = 0$ both are 0.

For the step, take a choice $(r, t_1, \dots, t_k)$ that picks $i$, and an item $q_i\sigma$. It contributes
$$\bigoplus_{\substack{\gamma : W \to U \\ q_i\rho\gamma = q_i\sigma}} \; \bigotimes_j v_n\big((q_{t_j}\rho_j\gamma)[t_j]\big)
\;=\; \bigoplus_{\substack{\gamma : W \to U \\ q_i\rho\gamma = q_i\sigma}} \; \bigotimes_j \tilde v_n\big(n_{t_j}(K_{t_j}\rho_j\gamma)\big)$$
by the induction hypothesis. Call the last product $\pi(\gamma)$. It depends only on the variables that the new
rule mentions.

The condition $q_i\rho\gamma = q_i\sigma$ says that $K_i\rho\gamma = K_i\sigma$ and $Z_i\rho\gamma = Z_i\sigma$. By
C2, $Z = Z_i\rho$ is a set of distinct variables, and they occur neither in $K_i\rho$ nor in $\pi$. So the
second half gives each variable in $Z$ exactly one value, and this has no effect on the rest. What remains is
$$\bigoplus_{\substack{\gamma : W \setminus Z \to U \\ K_i\rho\gamma = K_i\sigma}} \pi(\gamma).$$

We have $\mathrm{vars}(h\theta) = \mathrm{vars}(K_i\rho) \cup Z$, a disjoint union. So
$W \setminus Z = (W \setminus \mathrm{vars}(h\theta)) \cup \mathrm{vars}(K_i\rho)$. All variables that the new
rule mentions are in $W$, and by C2 not in $Z$. So $W \setminus Z$ is the set that `sum_over` sums over, and
by Lemma 1 the expression is the contribution of the new rule to $n_i(K_i\sigma)$.

For an input, the new rule is $n_i(K_i) \mathrel{\oplus}= q_i\zeta$ with the constraints of the type, where $\zeta$ sets each free argument to
one constant. By assumption this is the value of $q_i\sigma$ for every $\sigma$ with the same $K_i\sigma$. With a variable in
its place, the rule would sum over all of them.

Sums and products are continuous, so the equation holds in the limit. $\square$

**Why the variables of the head are left out of the scope.** The relation is not a sum over its free arguments. It has one value,
which holds for each of them. The rules that *use* it do sum over them, and there `$dom` records it:

```
h(X) += f(X,Y).          h_0 += f_0 * $dom(Y).        % Y is summed.  X is dropped, not summed.
f(X,Y) += w(1).          f_0 += w_0(1).
goal += h(1).            goal += h_0.
```

## 9. Evaluation

The solvers match the subgoals of a rule against the chart. `$dom` succeeds with the value 1 and binds
nothing. When all subgoals are matched, some variables may have no value. The rule is then $(h \mathrel{\oplus}= B)\theta$, and its
subgoals have the product $c$, whatever values these variables take.

**Theorem 5.** Let $L = \mathrm{vars}(B\theta) \setminus \mathrm{vars}(h\theta)$. The matches of this kind
contribute $c$ to each instance of $h\theta$ if $L = \emptyset$, and $c \otimes m$ otherwise.

*Proof.* This is Lemma 3 with constants for $B$. `$dom` is in $B$, so its variables are counted in $L$ if
nothing gave them a value. $\square$

`Program.multiple` returns this factor. `Solver` keeps a chart of ground items only. There, every subgoal that is
not a built-in gives all its variables a value, so $L \ne \emptyset$ is possible only for rules with built-ins,
and only these are checked.

**Zero.** The proof uses $0 \otimes \infty = 0$. During evaluation, a subgoal can be 0 while another one is $\infty$, since
an item that is not derived yet has the value 0. For ordinary floats the product would be `nan`. The semiring
has to keep its law, and `semirings.Float` does, with its own infinity `Float.inf`. An infinite value that comes from
elsewhere, such as `float('inf')` in a rule that was built by hand, has to go through `Float.lift`.

## 10. Assumptions and limits

- **Signs.** The sums must exist in any order. With negative weights this is an assumption about the program, as
  everywhere in dyna-pi. $\infty - \infty$ has no value.
- **Types.** Section 8 takes the input types and the rewrite rules from the user. It does not cover the types of `usefulness_analysis`. These
  leave out items that the outputs do not need, on purpose. For them the claim is only about the outputs, and it relies on that analysis.
- **Folding.** Theorem 3 does not show that the least solution is kept. That is the job of the size measure.
- **`newton` and `solve_linear`** stop with an error if a rule still has a built-in after its subgoal is matched.
- **Tolerances.** Constant folding drops factors below $10^{-7}$, except in a rule with `$dom`. The solvers ignore changes below their
  tolerance.
- **Derivation maps** (`Transform`) are not covered. If a variable is lost, they may stop with an error, as before.
- **Other steps** build a `Rule` directly. `hook`, `slash`, `lct`, `linearize` and `normalize_unification2` keep every
  subgoal and every head of the rules they start from, or replace a subgoal by one with the same arguments. So
  they cannot lose a variable. A new step should use `Rule.derive`. A test lists the functions that call `Rule`
  directly, so that a new one is noticed. It cannot tell whether such a call is right.
