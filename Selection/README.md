# Selection step · Local migration check

This is a compatibility check for the selection argument in the existing v14 proof of Theorem 3.1. It covers the abstract finite-prefix search. The Gaussian model and its reduction to that search are outside this check.

The proof in [Search.lean](Search.lean) comes from v14. The only edits to that file are the provenance comment, module header, public import and section visibility. [Solution.lean](Solution.lean) translates the original declarations `all_tests`, `rule` and `limit_least` into the statement in [Challenge.lean](Challenge.lean). The Challenge contains the statement placeholder required by Comparator. The Solution has no placeholder.

Given uniformly accurate finite-prefix scores, the search produces a sequence converging to the lexicographically least minimizing stream. A stream passes every stage test exactly when it minimizes the objective. This does not assume a unique minimizer.

## Reproduction

With elan installed, run these commands from this directory on Linux.

```sh
lake update
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The local migration test used Lean 4.36.0 and Mathlib v4.36.0. The two modules were compiled and exported separately. Comparator accepted the supplied exports with its sandbox disabled because this machine could not create the sandbox network namespace. A separate replay with con-ron in verified mode accepted 14,271 declarations in the solution export. The theorem depends on propext, Classical.choice and Quot.sound. These local checks do not constitute a Palomar run. The clean sandboxed commands above remain to be tested.
