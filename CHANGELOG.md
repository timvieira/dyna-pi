# Changelog

## Unreleased

- **The solvers are faster**, and there is only one implementation now. The default solver handles items with variables, and is still faster than
  the one that did not. `solver=1` is the same, but refuses such items. On 84 test programs, solving takes 4.9 instead of 13.6 seconds.
- An item that is waiting on the agenda keeps its place when it gets another update. On dense cycles, this takes far fewer steps, and the
  result is more precise. The order of the steps changes, so the last digits of values can change, too.
- `Program.is_range_restricted` is gone. It was only used to choose a solver.

## 0.10 (2026-12-28)

This version is mostly about correct values. We compared the solvers and transformations on many random programs, and fixed what
differed. It covers the changes since April 2026.

### You may have to change your code

- **`ks` and `ws` have no built-in meaning any more.** The type analysis used to know that they are lists. Now you say so, with the new
  `definitions` argument (#36):
  ```python
  p.type_analysis(..., definitions="ks([]). ks([X|Xs]) :- k(X), ks(Xs).")
  ```
- **Upgrade `semirings`.** Zero times infinity is now defined there, and older versions do not work (#32).
- **`abbreviate` refuses input types that share an item**, such as `i(X,Y)` with `X` free and `i(1,Y)`. Before, it counted facts twice (#35).
- **Builtins have no solution for values of the wrong type**, such as `Y is [] + 1`, and running the program warns about it. Before, this raised an
  error or failed, depending on which arguments were known. `Y is f(X) * 2` has no solution either, since `f(X)` is read as a plain term. `Y is 1/0`
  has no solution, and `Y is 0/0` raises `InstFault` (#42).
- **`type_analysis` refuses a constraint with the same name as an item**, as in `word(X,I) :- word(X,I), n(I).` with `inputs: word(_,_)`. Before,
  it silently lost types.
- `Rewrites` has no `ALLOW_FREE_MERGE` argument any more (#35).

### Type analysis

- New: say how large the input is, for the time and space bounds, as in `sizes="sizes: n. |at(W,I,K)| <= n. |at(W,+I,K)| <= 1."`. See
  [docs/sizes.md](docs/sizes.md).
- The time and space bounds know how many solutions builtins such as `Z is X + 1` have. Before, a variable that only a builtin determines made
  the bound infinite.
- The space bound looks at the bodies of the rules if the types say nothing. `b(Z) += a(X) * (Z is X + 1)` has at most as many items as `a`.
- Fixed: the time bound did not use what one subgoal says about the variables of the next, because substitutions ignore a `frozenset`. Some
  bounds are lower now.
- Rules such as `ks([X|Xs]) :- k(X), ks(Xs)` are used in both directions, but only for terms that occur. So the analysis stops, and types that are cut
  off at the depth limit keep what we know about them. In 830 test analyses, 222 types got sharper and none got less precise (#36).
- `ConstraintPropagation.overlaps` checks whether a set of rules can miss something, and names the rules to add (#36).
- Merging two types gives the most specific type that covers both, up to constraints without variables (#25, #36).
- Fixed: a goal could be called impossible when it is not, if a functional dependency made two compound terms equal (#36).
- Fixed: `covers` and `disjoint` were wrong for some types with free variables (#35).

### Solvers

- `solver2` and `scc_solver` count each derivation once, also when an item with variables matches several subgoals (#16).
- Fixed wrong or missing answers in `scc_solver`: inputs that also have rules (#8), items with free variables (#19), and with `magic=True`, outputs
  with a body (#10).
- Fixed: `scc_solver` could return an incomplete chart when the caller's time limit ran out. Now it raises `Timeout` (#24).
- Fixed: a variable without a value, as in `goal += w(1) * (X = Y)`, was not summed over (#28).
- Fixed: `scc_solver(magic=True)` raised a `KeyError` on some valid programs (#23).
- Magic templates do not demand facts, which are there from the start. Some programs finish now that did not before (#26).
- `solver2` looks items up by relation, so programs with many relations run faster (#37, #39).
- Fixed: `-3 is abs(X)` gave 3 and -3, and `Y is [] + 0` gave `[]`. Both have no solution (#42).

### Transformations

- **No variable disappears from a rule.** If a step removes the last mention of a variable, it leaves `$dom(X)`, so the sum over it is not lost (#30).
- `abbreviate` gives each derivation one type, and refuses to drop an argument that the rule needs. This fixes several wrong values (#17, #29, #35).
- Fixed: `abbreviate` could drop rules with free variables, such as `path(I,I)`, if its types came from a usefulness analysis for only some of the outputs (#40).
- Folds: `folds_by` does not offer folds that change the meaning (#20), and finds folds for definitions that do not use all of their arguments (#22).
- Fixed: `slash` and `lct` could lose derivations (#18).
- Fixed: two crashes on builtins, in `prune_fast` after `abbreviate` and in the safety check for folds (#21).
- Programs are equal if only the names of their variables differ, also when a variable is a factor (#33). Comparing rules with many similar subgoals is
  much faster (#37).

### Documentation

- `docs/dom.md`: why each transformation keeps the values.
- `docs/local-propagation.md`: how the type analysis reasons about constraints, with proofs and limitations. The paper is in `docs/type-analysis/`.

### Earlier in 2026

- `scc_solver` got magic templates (`magic=True`), and a first pass that finds the relevant items.
- Programs that are not range-restricted are solved with `solver2`, unless you choose a solver.
- `is/2` can evaluate relations that the program defines.
- Programs show their inputs and outputs in color, and `show_groundings` displays groundings that you can collapse.
- `pyproject.toml` replaces `setup.py`.
