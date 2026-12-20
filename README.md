# Witsenhausen’s counterexample · Migration for Palomar registration

**This repository serves only to migrate and register existing Lean results with [Palomar](https://palomar-registry.org/).** Kaiqing Zhang’s [original Lean 4.19.0 formalization](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean) predates this repository. The paper, the archived proofs, and the scope of the verification reported in the paper remain unchanged.

The [v14 source archive](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/parts) contains 12,166 project modules. The [original reproduction record](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/reproduction) documents a clean build on a second machine and checks of all 28 indexed declarations. The [supplement](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/all-pairs) records the characterization of all optimal pairs following Theorem 3.1.

Palomar requires a newer Lean toolchain, the module system, and a separate statement for comparison with each proof. Compatibility edits are confined to the registration copy. Commit dates and build logs here refer to migration and registry checks. The [original results index](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/all-pairs/results.tsv) and [verification notes](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean#cost-bounds-at-the-classical-parameters) document the original statements, including the hypotheses of the numerical bounds in Section 6.

**Palomar status** — Migration in progress. No entry has been submitted or registered.

## Migration scope

The [migration scripts](scripts/) cover the full v14 development, including the appendix proofs, inline results and numerical certificates, together with the all-optimal-pairs supplement. The [declaration index](scripts/results.tsv) tracks the 28 archived results and four supplementary declarations. Supporting lemmas are carried with their proofs.

The first planned submission pairs Theorem 3.1 with its corollary characterizing all optimal pairs. The [selection check](Selection/) tests one step of that argument locally. It is not a separate submission.
