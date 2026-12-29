# Input sizes

The time and space bounds of the type analysis are polynomials in the sizes of the input. This page is about how to say what those sizes are.

```python
S = p.type_analysis("""
word(W,I,K) :- at(W,I,K), w(W), pos(I), pos(K).
rewrite(X,Y,Z) :- k(X), k(Y), k(Z).
inputs: at(_,_,_); w(_); pos(_); k(_).
""", sizes="""
sizes: n, k, w.                % the size parameters

|k(X)| <= k.                   % at most k values of X
|w(W)| <= w.
|pos(I)| <= n + 1.
|at(W, I, K)| <= n.
|at(W, +I, K)| <= 1.           % for each I, at most one W and K
|at(W, I, +K)| <= 1.
""")
S.size(); S.runtime()
```

Without `sizes`, each constraint has a parameter of its own: `k(X)` has at most `k` solutions.

## Notation

`|c1, ..., cm| <= bound.` says: for each choice of values for the variables marked with `+`, at most `bound` choices of values for the other variables satisfy all of `c1, ..., cm`.

- **Constraints, not items.** The declarations are about the constraints in the bodies of the input types, which are declared with `inputs:` there. To bound an input item such as `word`, give its type a constraint of its own, like `at` above. The two need different names. The analysis cannot tell them apart otherwise, and raises an error.
- **Marks.** `+` goes on a variable, and marking one occurrence is enough.
- **`_`** is a variable that is used once, so it counts: `|at(_,I,_)|` is the number of facts, not of different `I`. For those, use a constraint such as `pos(I)`.
- **Bounds** have whole numbers, declared parameters, `+`, `*`, `^` with a constant exponent, and `min(...)`. All of these can only grow with the parameters. A parameter stands for a whole number that is at least 1.
- **Several constraints:** `|rewrite(+X,Y), k(Y)| <= g.` says that each `X` rewrites to at most `g` different `Y` with `k(Y)`.
- **Builtins** have no bound unless you give one: `|Z is +X * +Y| <= 1.`
- **What is not declared is infinite.** If a bound is infinite and a declaration may be missing, there is a warning that names the constraint.

The declarations have a grammar of their own (`dyna/analyze/sizes.py`), with the same terms and operators as Dyna. Nothing checks that they are true of your data.

## How the bound works

We want to bound the number of instances of a head $h$ that satisfy constraints $C$, once the variables $V$ have values. A declaration *applies* if some substitution $\theta$ turns each of its constraints into a member of $C$. Let $G$ be the variables of its marked terms after $\theta$, let $U$ be the variables of all its constraints after $\theta$, and let $b$ be its bound. This gives a step from any set $V\supseteq G$ to $V\cup U$, with cost $b$. The bound is
$$f(V)=1\ \text{ if }\ \mathrm{vars}(h)\subseteq V,\qquad f(V)=\min_{(G,U,b):\,G\subseteq V} b\cdot f(V\cup U)\ \text{ otherwise.}$$

**Proposition.** If the declarations are true, then for each choice of values for $V$, at most $f(V)$ instances of $h$ satisfy $C$.

*Proof.* By induction on the number of variables that are not in $V$. If the variables of $h$ are in $V$, there is at most one instance. Otherwise take the step with the least cost. Two different values for $U$, with the values of $V$ fixed, come from different solutions of the declaration that agree on its marked variables, because every variable of $U$ occurs in its constraints after $\theta$. So there are at most $b$ choices for $U$. For each of them, at most $f(V\cup U)$ instances remain, by induction. $\square$

It has to be an instance, and not just something that unifies. Otherwise `|rewrite("ROOT",Y)| <= 1` would bound all of `rewrite(X,Y)` by 1.

## Source

The notation comes from Vieira, Cotterell and Eisner, [*Automating the Analysis of Parsing Algorithms (and other Dynamic Programs)*](https://arxiv.org/abs/2512.23665), section 5.2. We differ in three ways: parameters are declared, a declaration has to cover the constraint and not only unify with it, and the bound minimizes over sets of variables, not over orders of the constraints.
