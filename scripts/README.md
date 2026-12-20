# Reproducing the registration copy

From the repository root, use Python 3.10+ and Git. Supply a fresh output directory for each run.

```sh
python3 scripts/prepare.py --scope construction --out Port
git apply --check --directory=Port scripts/compatibility.patch
git apply --directory=Port scripts/compatibility.patch
```

The script retrieves the published pieces from one fixed Git revision. It verifies the concatenated archive, each of the 12,166 indexed Lean source hashes, and the supplementary proof. It reads the archive in memory without unpacking arbitrary paths. Original inputs stay in the ignored cache. The patch applies only to the working copy.

| Scope | Original modules | Generated files including supplement |
| --- | ---: | ---: |
| construction (Theorem 3.1 and corollary) | 201 | 202 |
| analytic (Sections 2–5 and receiver results) | 983 | 984 |
| all | 12,166 | 12,171 |

Generation adjusts module visibility and import paths. Two long numerical tables are split between declarations in the full copy. The compatibility patch records further Mathlib API and tactic changes separately. In particular, the old singletons-have-measure-zero hypothesis is named NullSingletonClass in the target Mathlib. The generated files are migration inputs. The table counts files, not successful builds or registered declarations.

## Full migration scope

The first intended submission combines Theorem 3.1 with its all-optimal-pairs corollary. The selection comparison is an internal migration test. The full migration includes all modules in the v14 archive, including the appendix and inline proofs, plus the supplement. [results.tsv](results.tsv) lists the 28 original indexed declarations under the current numbering and the four supplement declarations. This index does not enumerate every supporting lemma.

For the entire source set, run from the repository root in a fresh checkout:

```sh
python3 scripts/prepare.py --scope all --out Port
git apply --directory=Port scripts/compatibility.patch
git apply --directory=Port scripts/numerical.patch
python3 scripts/targets.py Port
```

The last command generates RegistrationChecks.lean with type and axiom queries for the 32 declarations. It also works on narrower scopes and selects only modules present there. The numerical patch applies to the full scope only. Patches record the migration work to date. A clean build and comparison against the original types are required before submitting a result. Items labelled 6.1-conditional retain the hypotheses in their statements. The numerical upper bound and the weaker unconditional lower bound have their own entries.

## Incremental migration builds

From the generated Port directory, with Lean 4.36.0, the Mathlib revision
in Selection/lakefile.toml and its built dependencies on LEAN_PATH, run
`LEAN_PATH="$PWD:$LEAN_PATH" python3 ../scripts/lean_queue.py` on Linux
with GNU timeout. Use a fresh directory after changing the toolchain,
dependencies or import graph. Keep sources unchanged during a pass.

The queue defaults to two Lean processes. Set `LEAN_QUEUE_JOBS` to a positive
integer to change the limit. At startup the queue checks cached modules
in dependency order, including meta imports. It rebuilds interrupted modules
and their dependents. After independent work drains,
it retries timeouts and selected process interruptions serially, at most
twice per module. Proof errors require a source fix. Rerun after fixing
them. The queue skips current objects using source and import timestamps.
The local .queue.json records progress, failed modules and, at the end,
blocked dependents. A failed or incomplete build exits nonzero.
RegistrationChecks, when generated, runs last. This local build does
not perform Palomar comparison or submit any result.

## Local check of Theorem 3.1 and the all-optimal-pairs corollary

Use the construction scope and the compatibility patch above. In the
generated Port directory, with the same Lean and Mathlib environment, run

```sh
python3 ../scripts/check_construction.py --paired
```

This compiles the 201 original modules and the supplement. It compiles three further files in a temporary directory.
[ConstructionPair.lean](../Construction/ConstructionPair.lean) combines the
existing proofs for a single oracle output.
Its first theorem takes rational names for the two positive parameters.
Its second theorem gives simultaneous existence without requiring names
as inputs. Its third theorem retains the rational-input scan and bit bounds.

[PairStatement.lean](../Construction/PairStatement.lean) uses Mathlib alone to
define the Gaussian cost, admissibility, optimal policy classes and prefix
tests. [PairBridge.lean](../Construction/PairBridge.lean) proves agreement with
the archived predicates and applies these identities to the same oracle output.
The signal is identified almost everywhere under the source distribution and
the receiver almost everywhere under Lebesgue measure.

The script checks types and axiom dependencies for the 13 indexed declarations
in this scope and six interface and comparison theorems. It exports their dependencies
with `leanexport` and runs `con-ron --verified`. Omitting `--paired` checks
the 13 indexed declarations alone. Both modes are local checks. The separate
Palomar Challenge must state the mathematics independently of project imports.
