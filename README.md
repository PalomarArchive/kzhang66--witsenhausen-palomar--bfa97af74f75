# A constructive solution to Witsenhausen's counterexample in Lean 4

[Paper](https://github.com/kzhang66/kzhang66.github.io/blob/fa45a5cc616ef5d317e7a691380f3e1f3716d66f/assets/Witsenhausen-Counterexample/main.pdf) ·
[doi:10.5281/zenodo.25402366](https://doi.org/10.5281/zenodo.25402366) ·
[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

This repository states and proves the numbered results of Sections 2–5 of *A Constructive
Solution to Witsenhausen's Counterexample* (v14, December 18, 2026) in Lean 4 with Mathlib. The
statements are in [Challenge.lean](Challenge.lean), which imports Mathlib alone. They are
arranged for the [Palomar registry](https://palomar-registry.org/).

## The problem

A state $X\sim N(0,\sigma^2)$ and a noise $Z\sim N(0,1)$ are independent. The first controller
observes $X$ and moves the state to the signal $s(X)$. The second controller observes
$s(X)+Z$ and estimates the signal by $h(s(X)+Z)$. For $k,\sigma>0$, we minimize

$$
J(s,h)=k^2\,\mathbb E[(s(X)-X)^2]+\mathbb E[(s(X)-h(s(X)+Z))^2]
$$

over all pairs of Borel functions with finite cost. The first control law is $s(x)-x$ and
the second is $h$. Witsenhausen (1968) proved that an optimal pair exists and that a nonlinear
pair can outperform every affine one.

## What is proved

Each row names a theorem in the namespace `Witsenhausen`. The docstrings in
[Challenge.lean](Challenge.lean) give a full account of each statement.

| Paper | Lean theorem | Statement |
| --- | --- | --- |
| Lemma 2.1 | `compactness` | An optimal pair exists. If the costs of a sequence of pairs tend to the optimal cost, a subsequence converges in both actions to an optimal pair. |
| Lemma 2.2 | `branch_geometry` | Every optimal signal is strictly increasing, and is analytic with positive derivative off finitely many points of each compact interval. Across a jump, the convex envelope of its row potential is a chord. |
| Section 5.3 | `receivers_separate`, `receivers_may_agree_at_zero` | Fitted receivers of two signals with different laws agree only at isolated points, and such points can occur. |
| Lemma 3.2 | `universal_comparison` | The minimum of the encoded objective over all bit streams is the optimal cost. |
| Lemma 3.3 | `uniform_evaluation` | At every stage, one rational score and one pair of rational tables are accurate for all streams with a given prefix. |
| Section 3.2 | `selection_rule` | The search selects the first passing prefix, in lexicographic order, that does not precede the previous selection. |
| Theorem 3.1 | `global_construction` | For all $k,\sigma>0$, the searches return rational bounds within $2^{-q}$ of each other on the optimal cost and on the cost of the returned pair. Both control actions converge in mean square, along the entire sequence, to those of one globally optimal pair. |
| Corollary to Theorem 3.1 | `all_optimal_pairs` | The streams that pass every test encode exactly the globally optimal pairs, up to null sets. |
| Theorem 3.4 | `action_cover` | A search of $2^{O(b^2)}$ prefixes approximates the actions of every optimal pair within $2^{-b}$. |
| Theorem 3.5 | `signal_test` | A computable excess bounds the distance between the actions of a proposed signal and those of the returned one. The best responses to the refitted receivers converge with two derivatives on regular branches and locate each nondegenerate switch. |
| Theorem 4.1 | `two_jumps`, `two_discontinuities` | Near $k=0.2$ and $\sigma=5$, every optimal signal has a jump of height greater than $1$ in $(-5.4,5.4)$ and another of height greater than $1/2$ in $(-18,18)$. |
| Theorem 4.2 | `tail_jumps` | For $k\le0.21$ and $\sigma\ge4.99$, every optimal signal has infinitely many jumps in each tail, with heights that grow linearly. |
| Theorem 4.3 | `small_weight_cost`, `small_weight_jumps` | For small $k$, the optimal cost is $k^2$ times the mean squared error of rounding to a lattice of spacing $4\sqrt{\log(1/k)}$, uniformly over $\sigma$. The large jumps have this height and spacing asymptotically. |
| Theorem 5.1 | `finite_levels` | The sharp coefficient of $N^{-2}$ for signals with $N$ values, with explicit bounds for every $N$. |
| Theorem 5.2 | `gain_constraint` | The sharp coefficient of $L^{-1}$ when the first control law has Lipschitz constant at most $L$. |
| Proposition 5.3 | `affine_projection` | The loss of order $m^{-4}$ from a piecewise affine approximation on a regular branch. |
| Theorem 5.4 | `affine_pieces` | The sharp coefficient of $m^{-4}$ for signals with $m$ affine pieces, and the limiting distribution of the cuts. |

### The construction

`Witsenhausen.construct` is a definition in the Challenge whose value the Solution supplies. It
takes rational approximations $f_b,g_b$ of $k$ and $\sigma$ with errors at most $2^{-b}$, and
returns the sizes, scores, rational tables, selected prefixes and rational bounds of all
stages. The Solution defines it as a program on rational numbers
([Bridge/Program.lean](Bridge/Program.lean)), which Lean compiles. The theorems
`uniform_evaluation` and `selection_rule` specify what every stage returns, and the remaining
theorems of Section 3 hold for the same outputs.

### Correspondence with the paper

- Stage $n=0,1,2,\ldots$ in Lean is stage $q=n+1$ in the paper.
- The parameters are real numbers. In Theorem 4.3 the limits are taken along arbitrary
  sequences of parameters.
- The statements cover the size and the outputs of the searches. We prove the bounds on bit
  operations for rational parameters separately in
  [Wits/BitConclusion.lean](Wits/BitConclusion.lean).
- The constants in `uniform_evaluation` and `action_cover` may depend on the rational
  approximations of the parameters. Those in `signal_test` depend only on $k$ and $\sigma$.
- The numerical design and the bounds at the classical parameters in Section 6 of the paper
  are not part of these statements.

## Layout

| Path | Content |
| --- | --- |
| [Challenge.lean](Challenge.lean) | The statements, with every definition they use |
| [Solution.lean](Solution.lean) | The same statements, each proved by the theorem of the same name in `Bridge/` |
| [Bridge/](Bridge) | Proofs of these statements from the theorems of the library |
| [Wits/](Wits) | The library, 984 modules |
| [scripts/](scripts) | Source checks and the comparison script |

The proofs follow the paper. Gaussian convolution makes the observation density entire, and thus
a finite prefix of its Taylor coefficients determines the receiver up to a uniform error on a
compact interval. Minimizing a rational score over all prefixes of a given length then bounds the
optimal cost from below, and the selection rule makes every bit stabilize without assuming that the
optimal pair is unique. For Theorem 4.1, we show that a signal without the required jump costs more
than an explicit feasible pair. For the lower bounds in Section 5, we compare each constrained signal
with a best response to the receiver of an optimal pair.

## Checking the proofs

With [elan](https://github.com/leanprover/elan) installed, run the following from the repository
root.

```sh
lake exe cache get
lake build
```

The comparison used by the registry requires Linux with `bwrap`. It checks each proved statement
against the Challenge, confirms that only the axioms `propext`, `Quot.sound` and
`Classical.choice` occur, and replays the proofs with Lean's kernel and two independent kernels,
con-ron and NanoDa.

```sh
bash scripts/verify-comparator.sh
```

## Relation to the original formalization

The library was first developed in Lean 4.19 and is published with the paper at
[kzhang66.github.io](https://github.com/kzhang66/kzhang66.github.io/tree/fa45a5cc616ef5d317e7a691380f3e1f3716d66f/assets/Lean),
together with records of a clean build on a second machine and of a replay through the kernel.
Here we port the 984 modules that prove the results of Sections 2–5 to Lean 4.36 and its module
system. A comparison of the 6,179 declarations with their originals confirms that the statements and
definitions are the same, apart from Mathlib's new name `NullSingletonClass` for `NoAtoms` and one
definition written out to remain computable. The Challenge and the modules in `Bridge/` are new.

## Related formalizations

Several independent developments treat the same problem. Those of
[Wentao Li](https://github.com/VictorLiwentao/witsenhausen-counterexample),
[Joseph M. Shunia](https://github.com/jshunia/autoresearch/tree/main/ProofAtlas-422) and
[David Ganz](https://github.com/dgaz52/witsenhausen) construct optimal pairs for all positive
parameters. [Aram Valafar](https://github.com/Aram-Valafar/witsenhausen-counterexample) treats
uniqueness and numerical bounds at $k=0.2$ and $\sigma=5$. Section 1.1 of the paper discusses the
mathematical literature, including the existence results of Witsenhausen, the optimal transport
approach of Wu and Verdú, and the finite models of Saldi, Yüksel and Linder.

## Authorship and production

Kaiqing Zhang directed the project and is responsible for this repository. OpenAI's GPT-Astra
models were used extensively in the derivations, proofs and programs. GPT-6.3 Astra is an author of
the paper. The project started with earlier models, including Anthropic's Claude and OpenAI's
ChatGPT. GPT-6.3 Astra began the port to Lean 4.36, and Claude completed it and wrote the Challenge
and the modules in `Bridge/`.

## License

[Apache-2.0](LICENSE)
