# Witsenhausen’s counterexample · Palomar registration

This repository prepares [Kaiqing Zhang’s existing Lean formalization](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean) of *A Constructive Solution to Witsenhausen’s Counterexample* for registration with [Palomar](https://palomar-registry.org/).

**The paper and the original Lean 4.19.0 proofs remain unchanged.** The [v14 archive](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/parts) and [all-optimal-pairs supplement](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/all-pairs) are the reference versions for the results reported in the paper. This repository keeps registration work separate, including toolchain and module-system changes, statements for independent comparison, and submission metadata. Dates here refer to that preparation and any subsequent registration.

## Scope and status

Registration is in preparation. No Palomar verification or registration is claimed.

The first targets are Theorem 3.1 and its corollary. For every positive parameter pair, the construction selects a globally optimal pair of control laws. The corollary characterizes all optimal pairs up to null sets. The [original result index](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/all-pairs/results.tsv) maps the paper to the Lean declarations.

For the classical parameters, the [original verification notes](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean#cost-bounds-at-the-classical-parameters) separate the unconditional bounds from the sharper conditional statements. The unconditional Lean upper bound in Eq. (6.6) is available. The lower bound needed for the paper’s 24-decimal conclusion remains conditional in this source snapshot.
