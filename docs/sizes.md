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
- **Builtins** have bounds already, see below.
- **What is not declared is infinite.** If a bound is infinite and a declaration may be missing, there is a warning that names the constraint.

The declarations have a grammar of their own (`dyna/analyze/sizes.py`), with the same terms and operators as Dyna. Nothing checks that they are true of your data.

## Builtins

`BUILTIN_SIZES` in `dyna/analyze/sizes.py` lists how many solutions each builtin has. It applies with and without declarations of your own.

| Builtin | Known | At most |
|---|---|---|
| `X = Y` | either side | 1 |
| `Z is X + Y`, `Z is X - Y` | any two | 1 |
| `Z is X * Y` | `X` and `Y` | 1 |
| `Z is C * Y` | `Z`, if `C` is a constant other than 0 | 1 |
| `Z is X * C` | `Z`, if `C` is a positive constant | 1 |
| `Z is X / Y` | `Z` and `Y` | 1 |
| `Z is X / C` | `X`, if `C` is a positive constant | 1 |
| `C is X / Y` | `X`, if `C` is a constant other than 0 | 1 |
| `Z is -X`, `Z is +X`, `Z is !X` | either side | 1 |
| `Z is abs(X)` | `X` | 1 |
| `Z is abs(X)` | `Z` | 2 |
| `Z is min(X,Y)`, `max(X,Y)`, `X < Y`, `X == Y`, ... | `X` and `Y` | 1 |
| `Z is int(X)`, `Z is str(X)` | `X` | 1 |

- **Zero.** `0 is 0 * Y` holds for every number `Y`, and `Z is 0 / 0` for every `Z`. So a factor that may be 0 gives no bound.
- **Negative factors of strings.** `"" is X * -1` holds for every string `X`. In `Z is -1 * Y`, the first factor is a number, so `Y` is one, too.
- **Numbers are real numbers, not integers.** So `X < Y, Y < Z` gives no bound for `Y`, and `0 is 0 * Y` has uncountably many solutions. We write $\infty$ for every infinite number.
- **No entry:** `X < Y` and the other comparisons only filter. `X is Y + Z` with only `X` known can split a string in many places.
- **Exact arithmetic.** The table assumes finite numbers and no rounding. `inf is inf + Y` holds for every number `Y`.

## How the bound works

We want to bound the number of instances of a head $h$ that satisfy constraints $C$, once the variables $V$ have values. A declaration *applies* if some substitution $\theta$ turns each of its constraints into a member of $C$. Let $G$ be the variables of its marked terms after $\theta$, let $U$ be the variables of all its constraints after $\theta$, and let $b$ be its bound. This gives a step from any set $V\supseteq G$ to $V\cup U$, with cost $b$. The bound is
$$f(V)=1\ \text{ if }\ \mathrm{vars}(h)\subseteq V,\qquad f(V)=\min_{(G,U,b):\,G\subseteq V} b\cdot f(V\cup U)\ \text{ otherwise.}$$

**Proposition.** If the declarations are true, then for each choice of values for $V$, at most $f(V)$ instances of $h$ satisfy $C$.

*Proof.* By induction on the number of variables that are not in $V$. If the variables of $h$ are in $V$, there is at most one instance. Otherwise take the step with the least cost. Two different values for $U$, with the values of $V$ fixed, come from different solutions of the declaration that agree on its marked variables, because every variable of $U$ occurs in its constraints after $\theta$. So there are at most $b$ choices for $U$. For each of them, at most $f(V\cup U)$ instances remain, by induction. $\square$

It has to be an instance, and not just something that unifies. Otherwise `|rewrite("ROOT",Y)| <= 1` would bound all of `rewrite(X,Y)` by 1.

## Local variables

The type of an item cannot mention the local variables of its rules. For `b(Z) += a(X) * (Z is X + 1)` it says nothing about `Z`. If the bound from the types is infinite, we count the instances of an item $x$ from the rules, for given values of $V$:
$$\#(x,V)=\sum_{r}\sum_{C} f_{r,C}(V),$$
over the rules $r$ whose head unifies with $x$, and over the ways to choose a simple type for each subgoal. $C$ are the constraints of these types together with the builtins of $r$. $f_{r,C}$ is the bound from above for the head of $r$, with one more kind of step: if a subgoal $y$ does not depend on the head of $r$, we can go from $V$ to $V\cup\mathrm{vars}(y)$ at cost $\#(y,V\cap\mathrm{vars}(y))$.

**Proposition.** If the simple types cover all items, then for each choice of values for $V$, there are at most $\#(x,V)$ instances of $x$.

*Proof.* By induction on the strongly connected components of the relations, from below. Each item is the head of an instance of some rule $r$ whose subgoals are items. They have simple types, so the constraints $C$ of one of the choices hold. It is enough that $f_{r,C}$ bounds the heads for that choice. The proof is the one above. The new steps are sound by induction, because $y$ is in a lower component. $\square$

Recursive rules may use the types of all subgoals, but not their number. So `e(Z) += e(X) * b(Z)` is fine, and `b(Z) += b(X) * (Z is X + 1)` stays infinite, as it should.

## Source

The notation comes from Vieira, Cotterell and Eisner, [*Automating the Analysis of Parsing Algorithms (and other Dynamic Programs)*](https://arxiv.org/abs/2512.23665), section 5.2. We differ in three ways: parameters are declared, a declaration has to cover the constraint and not only unify with it, and the bound minimizes over sets of variables, not over orders of the constraints.
