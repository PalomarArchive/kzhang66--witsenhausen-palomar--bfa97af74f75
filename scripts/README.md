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

The queue runs up to two Lean processes. After independent work drains,
it retries timeouts and selected process interruptions serially, at most
twice per module. Proof errors require a source fix. Rerun after fixing
them. The queue skips current objects using source and import timestamps.
The local .queue.json records progress, failed modules and, at the end,
blocked dependents. A failed or incomplete build exits nonzero.
RegistrationChecks, when generated, runs last. This local build does
not perform Palomar comparison or submit any result.
