module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Order.PiLex

@[expose] public section

/-!
# Optimal control laws in Witsenhausen's counterexample

These are the results of Sections 2–5 of *A Constructive Solution to Witsenhausen's
Counterexample* (v14, December 18, 2026, <https://doi.org/10.5281/zenodo.25402366>).

A state `X ∼ N(0, σ²)` and a noise `Z ∼ N(0, 1)` are independent. The first controller sees
`X` and moves the state to the *signal* `s(X)`, at cost `k² (s(X) - X)²`. The second
controller sees only `s(X) + Z` and applies the *receiver* `h`, at cost
`(s(X) - h(s(X) + Z))²`. The first control law is `s(x) - x` and the second is `h`. The
parameters `k, σ > 0` are arbitrary unless a theorem restricts them.

The file has four parts.

* The model, and what holds for every optimal pair (Lemmas 2.1 and 2.2).
* The construction (Theorems 3.1, 3.4 and 3.5, Lemmas 3.2 and 3.3, and the
  characterization of all optimal pairs). `construct` maps rational approximations of `k`
  and `σ` to rational tables and bounds. Its value is supplied by the solution. The
  theorems below specify what it returns.
* Jumps of optimal signals (Theorems 4.1, 4.2 and 4.3).
* The excess cost when the signal has finitely many values (Theorem 5.1) or finitely many
  affine pieces (Theorem 5.4, Proposition 5.3), and when the first control law has a bounded
  Lipschitz constant (Theorem 5.2).

Stage `n = 0, 1, 2, …` here is stage `q = n + 1` of the paper. The statements below cover the
size and the outputs of the searches. The paper's bounds on bit operations for rational
parameters are proved separately in the library (`Wits/BitConclusion.lean`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen

/-! ## The model -/

/-- The law `N(0, σ²)` of the state. -/
def source (σ : ℝ) : Measure ℝ := gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- The law `N(0, 1)` of the noise. -/
def noise : Measure ℝ := gaussianReal 0 1

/-- A signal `s` and a receiver `h` are admissible if they are Borel measurable and both
terms of the expected cost are finite. -/
structure Admissible (σ : ℝ) (s h : ℝ → ℝ) : Prop where
  measurable_signal : Measurable s
  measurable_receiver : Measurable h
  finite_effort : Integrable (fun x => (s x - x) ^ 2) (source σ)
  finite_error : Integrable (fun w : ℝ × ℝ => (s w.1 - h (s w.1 + w.2)) ^ 2)
    ((source σ).prod noise)

/-- The expected cost `J(s, h) = k² E (s(X) - X)² + E (s(X) - h(s(X) + Z))²`. -/
def cost (k σ : ℝ) (s h : ℝ → ℝ) : ℝ :=
  k ^ 2 * ∫ x, (s x - x) ^ 2 ∂source σ +
    ∫ w, (s w.1 - h (s w.1 + w.2)) ^ 2 ∂(source σ).prod noise

/-- The optimal cost `J⋆`, the infimum over all admissible pairs. -/
def optimalCost (k σ : ℝ) : ℝ := sInf {c | ∃ s h, Admissible σ s h ∧ c = cost k σ s h}

/-- The density `p_s` of the observation `s(X) + Z`. -/
def observationDensity (σ : ℝ) (s : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ v, gaussianPDFReal v 1 y ∂(source σ).map s

/-- The fitted receiver `h_s(y) = E[s(X) | s(X) + Z = y]`, by Bayes' rule. -/
def fittedReceiver (σ : ℝ) (s : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ v, v * Real.exp (-(v - y) ^ 2 / 2) ∂(source σ).map s) /
    ∫ v, Real.exp (-(v - y) ^ 2 / 2) ∂(source σ).map s

/-- The estimation risk `R_h(v) = E (v - h(v + Z))²` at a fixed signal value `v`. -/
def risk (h : ℝ → ℝ) (v : ℝ) : ℝ := ∫ z, (v - h (v + z)) ^ 2 ∂noise

/-- The conditional cost `k² (v - x)² + R_h(v)` of the signal value `v` at the state `x`. -/
def rowCost (k : ℝ) (h : ℝ → ℝ) (x v : ℝ) : ℝ := k ^ 2 * (v - x) ^ 2 + risk h v

/-- `v` minimizes the conditional cost at the state `x`. -/
def MinimizesAt (k : ℝ) (h : ℝ → ℝ) (x v : ℝ) : Prop :=
  ∀ w, rowCost k h x v ≤ rowCost k h x w

/-- The minimum conditional cost `m_h(x)`. -/
def minCost (k : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := sInf (range (rowCost k h x))

/-- The excess conditional cost `G_h(x, v)`. -/
def excess (k : ℝ) (h : ℝ → ℝ) (x v : ℝ) : ℝ := rowCost k h x v - minCost k h x

/-- The optimal signals, each in its right-continuous version. The pair consists of the
signal and its fitted receiver. -/
def optimalSignals (k σ : ℝ) : Set (ℝ → ℝ) :=
  {t | Admissible σ t (fittedReceiver σ t) ∧
    cost k σ t (fittedReceiver σ t) = optimalCost k σ ∧
    ∀ x, Tendsto t (𝓝[>] x) (𝓝 (t x))}

/-- The distance between the actions of two policies run with the same `X` and `Z`. It is
the larger of the two root mean square differences. Each receiver acts on its own
observation. -/
def actionDist (σ : ℝ) (s d t h : ℝ → ℝ) : ℝ :=
  max √(∫ x, (s x - t x) ^ 2 ∂source σ)
    √(∫ w, (d (s w.1 + w.2) - h (t w.1 + w.2)) ^ 2 ∂(source σ).prod noise)

/-- **Lemma 2.1.** An optimal pair exists. If the costs of admissible pairs tend to the
optimal cost, a subsequence converges in both actions to an optimal pair. Along it the
observation densities and fitted receivers converge locally uniformly with their first
derivatives, the risks converge locally uniformly with their first two derivatives, and
the minimum and excess conditional costs converge locally uniformly. -/
theorem compactness (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∃ s h, Admissible σ s h ∧ cost k σ s h = optimalCost k σ) ∧
    ∀ s h : ℕ → ℝ → ℝ, (∀ n, Admissible σ (s n) (h n)) →
      Tendsto (fun n => cost k σ (s n) (h n)) atTop (𝓝 (optimalCost k σ)) →
      ∃ (j : ℕ → ℕ) (t : ℝ → ℝ), StrictMono j ∧
        Admissible σ t (fittedReceiver σ t) ∧
        cost k σ t (fittedReceiver σ t) = optimalCost k σ ∧
        Tendsto (fun n => actionDist σ (s (j n)) (h (j n)) t (fittedReceiver σ t))
          atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n => observationDensity σ (s (j n)))
          (observationDensity σ t) atTop ∧
        TendstoLocallyUniformly (fun n => deriv (observationDensity σ (s (j n))))
          (deriv (observationDensity σ t)) atTop ∧
        TendstoLocallyUniformly (fun n => fittedReceiver σ (s (j n)))
          (fittedReceiver σ t) atTop ∧
        TendstoLocallyUniformly (fun n => deriv (fittedReceiver σ (s (j n))))
          (deriv (fittedReceiver σ t)) atTop ∧
        (∀ n, ContDiff ℝ 2 (risk (fittedReceiver σ (s (j n))))) ∧
        ContDiff ℝ 2 (risk (fittedReceiver σ t)) ∧
        (∀ i ≤ 2, TendstoLocallyUniformly
          (fun n => deriv^[i] (risk (fittedReceiver σ (s (j n)))))
          (deriv^[i] (risk (fittedReceiver σ t))) atTop) ∧
        TendstoLocallyUniformly (fun n => minCost k (fittedReceiver σ (s (j n))))
          (minCost k (fittedReceiver σ t)) atTop ∧
        TendstoLocallyUniformly
          (fun n (z : ℝ × ℝ) => excess k (fittedReceiver σ (s (j n))) z.1 z.2)
          (fun z => excess k (fittedReceiver σ t) z.1 z.2) atTop := by
  sorry

/-- The left limit of a nondecreasing function. -/
def leftValue (t : ℝ → ℝ) (x : ℝ) : ℝ := sSup (t '' Iio x)

/-- The height `t(x+) - t(x-)` of the jump at `x` of a nondecreasing right-continuous
function. -/
def jump (t : ℝ → ℝ) (x : ℝ) : ℝ := t x - leftValue t x

/-- The function `H_h(v) = k² v² + R_h(v)`. -/
def rowPotential (k : ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ := k ^ 2 * v ^ 2 + risk h v

/-- The function `Φ_h(x) = sup_v {x v - H_h(v) / (2 k²)}`. -/
def conjugate (k : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (range fun v => x * v - rowPotential k h v / (2 * k ^ 2))

/-- The lower closed convex envelope of `H_h`, obtained by applying the transform twice. -/
def envelope (k : ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup (range fun x => 2 * k ^ 2 * (x * v - conjugate k h x))

/-- **Lemma 2.2.** An optimal signal is centered, has a linear growth bound, is strictly
increasing and unbounded in both directions, and is analytic with positive derivative off
a finite set on each compact interval. It is the right derivative of `Φ_h`. The potential
`H_h` agrees with its envelope on the support of the signal law. Across a jump the envelope
is a chord, and the excess conditional cost is the height of `H_h` above it. -/
theorem branch_geometry (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (t : ℝ → ℝ)
    (ht : t ∈ optimalSignals k σ) :
    let h := fittedReceiver σ t
    ∫ x, t x ∂source σ = 0 ∧ √(∫ x, t x ^ 2 ∂source σ) ≤ 2 * σ ∧
    (∀ x, |t x| ≤ 2 * |x| + 2 * σ) ∧
    StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto t atBot atBot ∧
    (∀ a b : ℝ, ∃ E : Set ℝ, E.Finite ∧
      ∀ x ∈ Icc a b, x ∉ E → AnalyticAt ℝ t x ∧ 0 < deriv t x) ∧
    (∀ x, HasDerivWithinAt (conjugate k h) (t x) (Ioi x) x) ∧
    (∀ v ∈ ((source σ).map t).support, envelope k h v = rowPotential k h v) ∧
    ∀ c, ∀ v ∈ Icc (leftValue t c) (t c),
      (∃ θ ∈ Icc (0 : ℝ) 1, v = (1 - θ) * leftValue t c + θ * t c ∧
        envelope k h v =
          (1 - θ) * rowPotential k h (leftValue t c) + θ * rowPotential k h (t c)) ∧
      excess k h c v = rowPotential k h v - envelope k h v := by
  sorry

/-- Two signals with different laws have fitted receivers that agree only at isolated
points. In particular they differ almost everywhere for every measure without atoms. -/
theorem receivers_separate (σ : ℝ) (hσ : 0 < σ) (s t : ℝ → ℝ) (hs : Measurable s)
    (ht : Measurable t) (hs' : Integrable (fun x => s x ^ 2) (source σ))
    (ht' : Integrable (fun x => t x ^ 2) (source σ))
    (hlaw : (source σ).map s ≠ (source σ).map t) :
    DiscreteTopology {y | fittedReceiver σ s y = fittedReceiver σ t y} ∧
    (∀ K : Set ℝ, IsCompact K →
      {y ∈ K | fittedReceiver σ s y = fittedReceiver σ t y}.Finite) ∧
    ∀ μ : Measure ℝ, NullSingletonClass μ →
      ∀ᵐ y ∂μ, fittedReceiver σ s y ≠ fittedReceiver σ t y := by
  sorry

/-- The receivers can agree at a point although the signal laws differ. A change of the
identity signal on `(-a, a)` can keep the receiver value at `0` and change it almost
everywhere. -/
theorem receivers_may_agree_at_zero (σ : ℝ) (hσ : 0 < σ) (a : ℝ) (ha : 0 < a) :
    ∃ s : ℝ → ℝ, Continuous s ∧ StrictMono s ∧ (∀ x, a ≤ |x| → s x = x) ∧
      0 < source σ {x | s x ≠ x} ∧ (source σ).map s ≠ (source σ).map id ∧
      fittedReceiver σ s 0 = fittedReceiver σ id 0 ∧
      ∀ μ : Measure ℝ, NullSingletonClass μ →
        ∀ᵐ y ∂μ, fittedReceiver σ s y ≠ fittedReceiver σ id y := by
  sorry

/-! ## The construction of a globally optimal pair -/

/-- An infinite sequence of bits. It encodes a receiver and prescribed signal values. -/
abbrev Stream := ℕ → Bool

/-- The number `1 - 2 ∑_l 2^{-(l+1)} b_l` in `[-1, 1]` given by the bits `b`. -/
def digitValue (b : Stream) : ℝ := 1 - 2 * ∑' l, if b l then (1 / 2 : ℝ) ^ (l + 1) else 0

/-- The bits of `r` for item `j` of one of two families. The family `false` holds Taylor
coefficients and the family `true` holds signal values. `Nat.pair` orders pairs by their
maximum, hence the first `2 N²` bits hold `N` bits for each of the first `N` items. -/
def bitRow (r : Stream) (family : Bool) (j : ℕ) : Stream :=
  fun l => r (2 * Nat.pair j l + family.toNat)

/-- The trial function `P_r` encoded by `r`, an entire function with `P_r(0) = 1` given by
its Taylor series with bounded coefficients. The normalized observation density
`p_s / p_s(0)` of every signal `s` with `E s(X)² ≤ 4 σ²` has this form. In general `P_r` need
not come from a density, and it can take negative values. -/
def encodedDensity (σ : ℝ) (r : Stream) (y : ℝ) : ℝ :=
  1 + ∑' j : ℕ, 4 * Real.exp (2 * σ ^ 2) * (2 / (Nat.sqrt (j + 1) : ℝ)) ^ (j + 1) *
    digitValue (bitRow r false j) * y ^ (j + 1)

/-- The receiver `d_r` built from `P_r`. If `P_r = p_s / p_s(0)` for a signal `s`, its fitted
receiver is `y + P_r'(y) / P_r(y)`. For an arbitrary stream the same formula is used with two
modifications. The denominator is at least `exp (-y² - 4 (σ + 1)²) / 4`, and the quotient is
clipped to absolute value at most `|y| + 2 (σ + 1)`. Thus, every stream gives a receiver of
linear growth. -/
def encodedReceiver (σ : ℝ) (r : Stream) (y : ℝ) : ℝ :=
  y + max (-(|y| + 2 * (σ + 1))) (min (|y| + 2 * (σ + 1))
    (deriv (encodedDensity σ r) y /
      max (encodedDensity σ r y) (1 / 4 * Real.exp (-y ^ 2 - 4 * (σ + 1) ^ 2))))

/-- The best response to `d_r`, the largest minimizer of the conditional cost at each
state. -/
def encodedSignal (k σ : ℝ) (r : Stream) (x : ℝ) : ℝ :=
  sSup {v | MinimizesAt k (encodedReceiver σ r) x v}

/-- The signal value that `r` prescribes at the state `x_j = x`. -/
def prescribedValue (k σ : ℝ) (r : Stream) (j : ℕ) (x : ℝ) : ℝ :=
  (2 * |x| + (2 + 2 * (σ + 1)) / k) * digitValue (bitRow r true j)

/-- The objective `F(r)` of the search, for a sequence of states `x_j`. The first term is
the cost of the best response to `d_r`. The second penalizes prescribed values that do not
minimize the conditional cost. -/
def objective (k σ : ℝ) (x : ℕ → ℝ) (r : Stream) : ℝ :=
  ∫ u, minCost k (encodedReceiver σ r) u ∂source σ +
    ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1 + ⌈x j ^ 2⌉₊) *
      min 1 (excess k (encodedReceiver σ r) (x j) (prescribedValue k σ r j (x j)))

/-- **Lemma 3.2.** The objective of every stream bounds the cost of its encoded pair from
above. Every admissible pair costs at least the objective of some stream. Hence the
minimum of the objective is the optimal cost. -/
theorem universal_comparison (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (x : ℕ → ℝ) :
    (∀ r, Admissible σ (encodedSignal k σ r) (encodedReceiver σ r) ∧
      optimalCost k σ ≤ cost k σ (encodedSignal k σ r) (encodedReceiver σ r) ∧
      cost k σ (encodedSignal k σ r) (encodedReceiver σ r) ≤ objective k σ x r) ∧
    (∀ s h, Admissible σ s h → ∃ r, objective k σ x r ≤ cost k σ s h) ∧
    sInf (range (objective k σ x)) = optimalCost k σ := by
  sorry

/-- A rational table. It takes the value `value i` on the cell `[i / mesh, (i + 1) / mesh)`
within `[-radius, radius]` and vanishes outside. The list `changes` prescribes its values
at finitely many rational points. The first entry for a point counts. -/
structure Table where
  radius : ℚ
  mesh : ℕ
  value : ℤ → ℚ
  changes : List (ℚ × ℚ)

/-- The step function on the real line given by a rational table. -/
def Table.law (T : Table) (x : ℝ) : ℝ :=
  T.changes.foldr (fun c y => if x = (c.1 : ℝ) then (c.2 : ℝ) else y)
    (if |x| ≤ (T.radius : ℝ) then (T.value ⌊x * (T.mesh : ℝ)⌋ : ℝ) else 0)

/-- The output of the finite searches at all stages. -/
structure Search where
  /-- The number `N` of retained items at each stage. A description is a prefix of
  `2 N²` bits. -/
  size : ℕ → ℕ
  /-- The states with prescribed signal values. -/
  state : ℕ → ℚ
  /-- The score of a description. Only the prefix of the stream matters. -/
  score : ℕ → Stream → ℚ
  /-- The table of the signal given by a description. -/
  signal : ℕ → Stream → Table
  /-- The table of the receiver given by a description. -/
  receiver : ℕ → Stream → Table
  /-- The descriptions selected so far. Entry `n + 1` is selected at stage `n`. -/
  selected : ℕ → Stream
  /-- The lower bound on the optimal cost at each stage. -/
  lower : ℕ → ℚ
  /-- The upper bound on the cost of the selected pair at each stage. -/
  upper : ℕ → ℚ

namespace Search

/-- The description of `r` at stage `n`, padded by zeros. -/
def description (P : Search) (n : ℕ) (r : Stream) : Stream :=
  fun i => if i < 2 * P.size n ^ 2 then r i else false

/-- The test at stage `n`. The score is within `3 η` of the minimum score, where
`η = 2^{-(n+4)}`. -/
def Passes (P : Search) (n : ℕ) (r : Stream) : Prop :=
  ∀ t, P.score n (P.description n r) ≤ P.score n (P.description n t) + 3 * (1 / 2) ^ (n + 4)

/-- The signal returned at stage `n`. -/
def signalLaw (P : Search) (n : ℕ) : ℝ → ℝ := (P.signal n (P.selected (n + 1))).law

/-- The receiver returned at stage `n`. -/
def receiverLaw (P : Search) (n : ℕ) : ℝ → ℝ := (P.receiver n (P.selected (n + 1))).law

end Search

/-- The rational numbers `f 1, f 2, …` approximate `x` with error at most `2^{-b}`. -/
def Approximates (f : ℕ → ℚ) (x : ℝ) : Prop := ∀ b, 0 < b → |(f b : ℝ) - x| ≤ (1 / 2) ^ b

/-- The construction of Section 3, a definition whose value the solution supplies. Its only
inputs are the rational approximations of `k` and `σ`, with proofs that they approximate
positive numbers. The intended value is the finite search of the paper. The solution defines
it as a program on rational numbers, which Lean compiles.

The theorems below determine what it returns. `uniform_evaluation` fixes the states and
bounds the scores and tables of every description at every stage. `selection_rule` fixes the
selected descriptions and both bounds in terms of the scores. `global_construction`,
`all_optimal_pairs`, `action_cover` and `signal_test` then hold for these outputs. -/
def construct (f g : ℕ → ℚ) (hf : ∃ k, 0 < k ∧ Approximates f k)
    (hg : ∃ σ, 0 < σ ∧ Approximates g σ) : Search := by
  sorry

/-- **Lemma 3.3.** The scores and tables approximate the objective and the encoded pair
uniformly over all streams with a given description. The states enumerate the rational
numbers. The number of retained items grows linearly. The tables have a common linear growth
bound. The constants may depend on the inputs of the construction. -/
theorem uniform_evaluation (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    let x : ℕ → ℝ := fun j => P.state j
    Function.Bijective P.state ∧ StrictMono P.size ∧ (∃ C, ∀ n, P.size n ≤ C * (n + 1)) ∧
    (∀ n r, Admissible σ (P.signal n (P.description n r)).law
        (P.receiver n (P.description n r)).law ∧
      |(P.score n (P.description n r) : ℝ) - objective k σ x r| ≤ (1 / 2) ^ (n + 4) / 2 ∧
      cost k σ (P.signal n (P.description n r)).law (P.receiver n (P.description n r)).law ≤
        P.score n (P.description n r) + (1 / 2) ^ (n + 4) / 2) ∧
    (∃ C : ℝ, ∀ n r y, |(P.signal n (P.description n r)).law y| ≤ C * (1 + |y|) ∧
      |(P.receiver n (P.description n r)).law y| ≤ C * (1 + |y|)) ∧
    (∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r y, |y| ≤ M →
      |(P.receiver n (P.description n r)).law y - encodedReceiver σ r y| < ε) ∧
    (∀ M : ℝ, ∀ᶠ n in atTop, ∃ E : Finset ℚ, ∀ r y, |y| ≤ M → (∀ q ∈ E, y ≠ q) →
      excess k (encodedReceiver σ r) y ((P.signal n (P.description n r)).law y) ≤
        9 * ((1 / 2) ^ (n + 4) / 100)) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ r,
      |(P.signal n (P.description n r)).law (x j) - prescribedValue k σ r j (x j)| < ε := by
  sorry

/-- **Selection rule of Section 3.2.** At each stage the search selects the first
description, in lexicographic order, that passes the test and does not precede the
previous one. The bounds are explicit in the minimum score. -/
theorem selection_rule (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    P.selected 0 = (fun _ => false) ∧
    (∀ n, IsLeast {r : Lex Stream | P.description n (ofLex r) = ofLex r ∧
      P.Passes n (ofLex r) ∧ toLex (P.selected n) ≤ r} (toLex (P.selected (n + 1)))) ∧
    ∀ n, ∃ r, (∀ t, P.score n (P.description n r) ≤ P.score n (P.description n t)) ∧
      P.lower n = P.score n (P.description n r) - (1 / 2) ^ (n + 4) / 2 ∧
      P.upper n = P.score n (P.description n r) + 7 * (1 / 2) ^ (n + 4) / 2 := by
  sorry

/-- **Theorem 3.1.** For all `k, σ > 0`, given by rational approximations, the construction
returns rational tables and rational bounds at each stage with
`L ≤ J⋆ ≤ J(s, d) ≤ U` and `U - L ≤ 2^{-(n+1)}`. The tables determine a pair `(t, h)` at
every real input. The first control law `t(x) - x` is an iterated limit of right averages
and `h` is a pointwise limit. This pair is globally optimal. Both control actions converge
in mean square along the entire sequence. The signals converge at each continuity point of
`t` and at each rational input, and the receivers converge locally uniformly. The limit is
the encoded pair of the lexicographically least minimizer of the objective. -/
theorem global_construction (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    (∀ n, Admissible σ (P.signalLaw n) (P.receiverLaw n) ∧
      (P.lower n : ℝ) ≤ optimalCost k σ ∧
      optimalCost k σ ≤ cost k σ (P.signalLaw n) (P.receiverLaw n) ∧
      cost k σ (P.signalLaw n) (P.receiverLaw n) ≤ P.upper n ∧
      P.upper n - P.lower n ≤ (1 / 2) ^ (n + 1)) ∧
    ∃ t h : ℝ → ℝ,
      (∀ x, ∃ A : ℕ → ℝ,
        (∀ j, Tendsto (fun n => 2 ^ j * ∫ z in x..x + (1 / 2) ^ j, (P.signalLaw n z - z))
          atTop (𝓝 (A j))) ∧
        Tendsto A atTop (𝓝 (t x - x))) ∧
      (∀ y, Tendsto (fun n => P.receiverLaw n y) atTop (𝓝 (h y))) ∧
      Admissible σ t h ∧ cost k σ t h = optimalCost k σ ∧
      (∀ s d, Admissible σ s d → cost k σ t h ≤ cost k σ s d) ∧
      Tendsto (fun n => actionDist σ (P.signalLaw n) (P.receiverLaw n) t h) atTop (𝓝 0) ∧
      (∀ x, ContinuousAt t x ∨ (∃ q : ℚ, x = q) →
        Tendsto (fun n => P.signalLaw n x) atTop (𝓝 (t x))) ∧
      TendstoLocallyUniformly P.receiverLaw h atTop ∧
      ∃ r : Stream, Tendsto P.selected atTop (𝓝 r) ∧
        t = encodedSignal k σ r ∧ h = encodedReceiver σ r ∧
        IsLeast {u : Lex Stream |
          objective k σ (fun j => P.state j) (ofLex u) = optimalCost k σ} (toLex r) := by
  sorry

/-- **Characterization of all optimal pairs** (corollary to Theorem 3.1). A stream
minimizes the objective if and only if its descriptions pass the test at every stage. An
admissible pair is globally optimal if and only if it is the encoded pair of such a stream,
up to null sets. No uniqueness is assumed. -/
theorem all_optimal_pairs (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    (∀ r, (∀ n, P.Passes n r) ↔
      ∀ u, objective k σ (fun j => P.state j) r ≤ objective k σ (fun j => P.state j) u) ∧
    ∀ s h, Admissible σ s h →
      (cost k σ s h = optimalCost k σ ↔
        ∃ r, (∀ n, P.Passes n r) ∧ s =ᵐ[source σ] encodedSignal k σ r ∧
          h =ᵐ[volume] encodedReceiver σ r) := by
  sorry

/-- **Theorem 3.4.** For each precision `2^{-b}` there is a stage `n + 1 = O(b)` at which the
tables of the retained descriptions approximate the actions of every optimal pair. Through
that stage the search examines at most `2^{O(b²)}` descriptions. The implied constants may
depend on the inputs of the construction. -/
theorem action_cover (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    ∃ C D : ℕ, ∀ b : ℕ, 1 ≤ b → ∃ n : ℕ, b ≤ n + 1 ∧ n + 1 ≤ C * b ∧
      ∑ j ∈ Finset.range (n + 1), 2 ^ (2 * P.size j ^ 2) ≤ 2 ^ (D * b ^ 2) ∧
      ∀ t h, Admissible σ t h → cost k σ t h = optimalCost k σ →
        ∃ r, P.description n r = r ∧ P.Passes n r ∧
          Admissible σ (P.signal n r).law (P.receiver n r).law ∧
          cost k σ (P.signal n r).law (P.receiver n r).law ≤
            optimalCost k σ + 4 * (1 / 2) ^ (n + 4) ∧
          actionDist σ (P.signal n r).law (P.receiver n r).law t h < (1 / 2) ^ b := by
  sorry

/-- The switch of `t` at `c` between the values `a < b` is approached by exactly one switch
of `B n` in a neighbourhood of `c`, with its two one-sided values. -/
def ApproachesSwitch (B : ℕ → ℝ → ℝ) (c a b : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y, |y - c| < δ ∧ 0 < jump (B n) y ∧
    (∀ z, |z - c| < δ → 0 < jump (B n) z → z = y) ∧
    |y - c| < ε ∧ |leftValue (B n) y - a| < ε ∧ |B n y - b| < ε

/-- **Theorem 3.5.** Refit the receiver to the signal returned at stage `n`, and let `Γ` be
the cost of a proposed signal `a` with this receiver minus the lower bound `L`. Then `Γ` and
the gap `U - L` bound the distance between the actions of `a` and of the returned signal,
each with its fitted receiver. Here `a` is any Borel signal with finite second moment, and
`Γ` is defined by real integrals. The constants depend only on `k` and `σ`. For any sequence
of proposed signals, the actions converge to those of the optimal pair of Theorem 3.1 if and
only if `Γ → 0`. The best responses `B n` to the refitted receivers have this property. They
converge with two derivatives where the minimizer is unique and the optimal signal is
analytic, and they approach each switch with exactly two nondegenerate minimizers. -/
theorem signal_test (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (f g : ℕ → ℚ) (hf : Approximates f k)
      (hg : Approximates g σ),
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    let refit : ℕ → ℝ → ℝ := fun n => fittedReceiver σ (P.signalLaw n)
    let Γ : ℕ → (ℝ → ℝ) → ℝ := fun n a => cost k σ a (refit n) - P.lower n
    let Ψ : ℝ → ℝ := fun e => √(c₁ * √e + c₂ * e)
    (∀ n a, Measurable a → Integrable (fun x => a x ^ 2) (source σ) →
      actionDist σ a (fittedReceiver σ a) (P.signalLaw n) (refit n) ≤
        √(Γ n a) + Ψ (Γ n a) + Ψ (P.upper n - P.lower n)) ∧
    ∃ t h : ℝ → ℝ, Admissible σ t h ∧ cost k σ t h = optimalCost k σ ∧
      (∀ y, Tendsto (fun n => P.receiverLaw n y) atTop (𝓝 (h y))) ∧
      Tendsto (fun n => actionDist σ (P.signalLaw n) (P.receiverLaw n) t h) atTop (𝓝 0) ∧
      (∀ x, Tendsto t (𝓝[>] x) (𝓝 (t x))) ∧
      (∀ a : ℕ → ℝ → ℝ, (∀ n, Measurable (a n)) →
        (∀ n, Integrable (fun x => a n x ^ 2) (source σ)) →
        (Tendsto (fun n => actionDist σ (a n) (fittedReceiver σ (a n)) t h) atTop (𝓝 0) ↔
          Tendsto (fun n => Γ n (a n)) atTop (𝓝 0))) ∧
      ∃ B : ℕ → ℝ → ℝ,
        (∀ n x, IsGreatest {v | MinimizesAt k (refit n) x v} (B n x)) ∧
        Tendsto (fun n => Γ n (B n)) atTop (𝓝 0) ∧
        Tendsto (fun n => actionDist σ (B n) (fittedReceiver σ (B n)) t h) atTop (𝓝 0) ∧
        (∀ I : Set ℝ, IsCompact I → (∀ x ∈ I, AnalyticAt ℝ t x) →
          (∀ x ∈ I, ∀ v, MinimizesAt k h x v → v = t x) →
          (∀ᶠ n in atTop, ∀ x ∈ I, AnalyticAt ℝ (B n) x) ∧
          ∀ i ≤ 2, TendstoUniformlyOn (fun n => deriv^[i] (B n)) (deriv^[i] t) atTop I) ∧
        ∀ c a b : ℝ, a < b → {v | MinimizesAt k h c v} = {a, b} →
          0 < deriv^[2] (rowCost k h c) a → 0 < deriv^[2] (rowCost k h c) b →
          ApproachesSwitch B c a b := by
  sorry

/-! ## Jumps of optimal signals -/

/-- **Theorem 4.1.** Near the classical parameters `k = 1/5` and `σ = 5`, every optimal
signal has a jump of height greater than one in `(-5.4, 5.4)` and another of height greater
than `1/2` in `(-18, 18)`. The support of its law has a gap longer than one. -/
theorem two_jumps (k σ : ℝ) (hk : k ∈ Icc 0.1998 0.2002) (hσ : σ ∈ Icc 4.998 5.002)
    (t : ℝ → ℝ) (ht : t ∈ optimalSignals k σ) :
    (∃ c ∈ Ioo (-5.4) 5.4, 1 < jump t c ∧
      ∃ r ∈ Ioo (-18) 18, r ≠ c ∧ 1 / 2 < jump t r) ∧
    ∃ a b, 1 < b - a ∧ a ∈ ((source σ).map t).support ∧ b ∈ ((source σ).map t).support ∧
      Disjoint (Ioo a b) ((source σ).map t).support := by
  sorry

/-- **Theorem 4.1 for all versions.** Every optimal pair has such a signal up to a null set,
and the given version is itself discontinuous at both jumps. -/
theorem two_discontinuities (k σ : ℝ) (hk : k ∈ Icc 0.1998 0.2002)
    (hσ : σ ∈ Icc 4.998 5.002) (s h : ℝ → ℝ) (ha : Admissible σ s h)
    (ho : cost k σ s h = optimalCost k σ) :
    ∃ t ∈ optimalSignals k σ, s =ᵐ[source σ] t ∧
      ∃ c ∈ Ioo (-5.4) 5.4, 1 < jump t c ∧ ¬ ContinuousAt s c ∧
        ∃ r ∈ Ioo (-18) 18, r ≠ c ∧ 1 / 2 < jump t r ∧ ¬ ContinuousAt s r := by
  sorry

/-- **Theorem 4.2.** For `k ≤ 0.21` and `σ ≥ 4.99`, every optimal signal has a jump of height
greater than `1.075 |r| / σ²` at some `r` in each interval `(ρ, 2ρ)` and `(-2ρ, -ρ)` with
`ρ` sufficiently large. In particular, it has infinitely many jumps in each tail. -/
theorem tail_jumps (k σ : ℝ) (hk : 0 < k) (hk' : k ≤ 0.21) (hσ : 4.99 ≤ σ) (t : ℝ → ℝ)
    (ht : t ∈ optimalSignals k σ) :
    ∀ᶠ ρ : ℝ in atTop,
      (∃ r ∈ Ioo ρ (2 * ρ), 1.075 / σ ^ 2 * |r| < jump t r) ∧
      ∃ r ∈ Ioo (-2 * ρ) (-ρ), 1.075 / σ ^ 2 * |r| < jump t r := by
  sorry

/-- The mean square distance `M_σ(w)` from the state to the lattice `w ℤ`. -/
def latticeError (σ w : ℝ) : ℝ :=
  ∫ x, Metric.infDist x (range fun n : ℤ => w * (n : ℝ)) ^ 2 ∂source σ

/-- **Theorem 4.3, uniform cost.** With `D = log (1/k) ≥ 16`, the ratio of the optimal cost
to `k² M_σ(4 √D)` lies between `1 - 4 log D / D` and `1 + 2 log D / D`, for every `σ`. -/
theorem small_weight_cost (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ)
    (hD : 16 ≤ Real.log (1 / k)) :
    let D := Real.log (1 / k)
    1 - 4 * (Real.log D / D) ≤ optimalCost k σ / (k ^ 2 * latticeError σ (4 * √D)) ∧
    optimalCost k σ / (k ^ 2 * latticeError σ (4 * √D)) ≤ 1 + 2 * (Real.log D / D) := by
  sorry

/-- **Theorem 4.3, asymptotic jumps.** Let `k → 0` and `σ / a → ∞`, where
`a = √(log (1/k))`. The optimal cost is asymptotic to `(4/3) k² log (1/k)`. The first
control action accounts for all of its leading term. The number of jumps of height at
least `γ a` in `[-A σ, A σ]` is asymptotic to `A σ / (2 a)`, for `0 < γ < 4`. All but
`o(σ / a)` of these heights lie within `ε a` of `4 a`. -/
theorem small_weight_jumps (k σ : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hσ : ∀ n, 0 < σ n)
    (t : ℕ → ℝ → ℝ) (ht : ∀ n, t n ∈ optimalSignals (k n) (σ n))
    (hk₀ : Tendsto k atTop (𝓝 0))
    (hσ₀ : Tendsto (fun n => σ n / √(Real.log (1 / k n))) atTop atTop) :
    let D : ℕ → ℝ := fun n => Real.log (1 / k n)
    Tendsto (fun n => optimalCost (k n) (σ n) / (k n ^ 2 * D n)) atTop (𝓝 (4 / 3)) ∧
    Tendsto (fun n => (∫ x, (t n x - x) ^ 2 ∂source (σ n)) / D n) atTop (𝓝 (4 / 3)) ∧
    Tendsto (fun n => (∫ x, risk (fittedReceiver (σ n) (t n)) (t n x) ∂source (σ n)) /
      (k n ^ 2 * D n)) atTop (𝓝 0) ∧
    ∀ A γ : ℝ, 0 < A → 0 < γ → γ < 4 →
      let large : ℕ → Set ℝ := fun n => {r | |r| ≤ A * σ n ∧ γ * √(D n) ≤ jump (t n) r}
      (∀ᶠ n in atTop, (large n).Finite) ∧
      Tendsto (fun n => ((large n).ncard : ℝ) / (A * σ n / (2 * √(D n)))) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n =>
          ({r ∈ large n | ε * √(D n) < |jump (t n) r - 4 * √(D n)|}.ncard : ℝ) /
            (σ n / √(D n))) atTop (𝓝 0) := by
  sorry

/-! ## The cost of constraining the signal or the first control law -/

/-- The density of `N(0, σ²)`. -/
def sourceDensity (σ x : ℝ) : ℝ := gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x

/-- `s` takes at most `N` values. -/
def HasLevels (N : ℕ) (s : ℝ → ℝ) : Prop := ∃ A : Finset ℝ, A.card ≤ N ∧ ∀ x, s x ∈ A

/-- The optimal cost `J_N` with at most `N` signal values. -/
def levelCost (k σ : ℝ) (N : ℕ) : ℝ :=
  sInf {c | ∃ s h, Admissible σ s h ∧ HasLevels N s ∧ cost k σ s h = c}

/-- The unnormalized density `(f t')^{1/3}` of quantization cells, where `f` is the source
density. -/
def cellDensity (σ : ℝ) (t : ℝ → ℝ) (x : ℝ) : ℝ :=
  (sourceDensity σ x * deriv t x) ^ (1 / 3 : ℝ)

/-- The coefficient `A(t) = (k² / 12) (∫ (f t')^{1/3})³`. -/
def levelCoeff (k σ : ℝ) (t : ℝ → ℝ) : ℝ := k ^ 2 / 12 * (∫ x, cellDensity σ t x) ^ 3

/-- **Theorem 5.1.** The excess cost `J_N - J⋆` is of exact order `N^{-2}`, with explicit
constants for every `N`, and `N² (J_N - J⋆)` tends to the minimum of `A(t)` over the optimal
signals. This minimum is positive. Every mean square limit of `N`-level signals with cost
`J_N + o(N^{-2})` attains it. For each optimal `t` there are nondecreasing `N`-level signals
with coefficient `A(t)` whose fraction of values on each interval tends to the share of that
interval in the integral of `(f t')^{1/3}`. -/
theorem finite_levels (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∀ N : ℕ, 1 ≤ N →
      2 * gaussianPDFReal 0 1 1 / (3 * (1 + (13 + 144 * σ ^ 2) / k ^ 2)) *
          (k ^ 2 * σ ^ 2 / N ^ 2) ≤ levelCost k σ N - optimalCost k σ ∧
      levelCost k σ N - optimalCost k σ < 96 * k ^ 2 * σ ^ 2 / N ^ 2) ∧
    (∀ t ∈ optimalSignals k σ, Integrable (cellDensity σ t) ∧ 0 < ∫ x, cellDensity σ t x) ∧
    ∃ A₀ : ℝ, 0 < A₀ ∧ IsLeast (levelCoeff k σ '' optimalSignals k σ) A₀ ∧
      Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (levelCost k σ N - optimalCost k σ))
        atTop (𝓝 A₀) ∧
      (∀ (N : ℕ → ℕ) (s h : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
        (∀ n, Admissible σ (s n) (h n)) → (∀ n, HasLevels (N n) (s n)) →
        Tendsto N atTop atTop →
        Tendsto (fun n => (N n : ℝ) ^ 2 * (cost k σ (s n) (h n) - levelCost k σ (N n)))
          atTop (𝓝 0) →
        MemLp u 2 (source σ) →
        Tendsto (fun n => ∫ x, (s n x - u x) ^ 2 ∂source σ) atTop (𝓝 0) →
        ∃ t ∈ optimalSignals k σ, u =ᵐ[source σ] t ∧ levelCoeff k σ t = A₀) ∧
      ∀ t ∈ optimalSignals k σ, ∀ N : ℕ → ℕ, Tendsto N atTop atTop → (∀ n, 0 < N n) →
        ∃ s : ℕ → ℝ → ℝ, (∀ n, Admissible σ (s n) (fittedReceiver σ t) ∧
          HasLevels (N n) (s n) ∧ Monotone (s n)) ∧
          Tendsto (fun n => (N n : ℝ) ^ 2 *
            (cost k σ (s n) (fittedReceiver σ t) - optimalCost k σ))
            atTop (𝓝 (levelCoeff k σ t)) ∧
          ∀ a b, Tendsto (fun n => ((s n '' Ioc a b).ncard : ℝ) / N n) atTop
            (𝓝 ((∫ x in Ioc a b, cellDensity σ t x) / ∫ x, cellDensity σ t x)) := by
  sorry

/-- The first control law `s(x) - x` has Lipschitz constant at most `L`. -/
def HasGain (L : ℝ) (s : ℝ → ℝ) : Prop := ∀ x y, |(s x - x) - (s y - y)| ≤ L * |x - y|

/-- The optimal cost with gain at most `L`. -/
def gainCost (k σ L : ℝ) : ℝ :=
  sInf {c | ∃ s h, Admissible σ s h ∧ HasGain L s ∧ cost k σ s h = c}

/-- The coefficient `B(t)`. At each value `v`, let `c` be the first state with `v ≤ t(c)`.
The integrand is the source density at `c` times the excess conditional cost of `v` at `c`.
It vanishes unless `v` is skipped by a jump at `c`. -/
def gainCoeff (k σ : ℝ) (t : ℝ → ℝ) : ℝ :=
  ∫ v, sourceDensity σ (sInf {x | v ≤ t x}) *
    (rowCost k (fittedReceiver σ t) (sInf {x | v ≤ t x}) v -
      rowCost k (fittedReceiver σ t) (sInf {x | v ≤ t x}) (t (sInf {x | v ≤ t x})))

/-- **Theorem 5.2.** As the gain bound `L` tends to infinity, `L` times the excess cost tends
to the minimum of `B(t)` over the optimal signals. The minimum is positive if and only if
every optimal signal has a jump. Every mean square limit of signals with gain `L` and cost
within `o(1/L)` of the constrained optimum attains it. Near the classical parameters there
is an explicit lower bound for every `L`. -/
theorem gain_constraint (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∃ B₀ : ℝ, IsLeast (gainCoeff k σ '' optimalSignals k σ) B₀ ∧
      Tendsto (fun L : ℝ => L * (gainCost k σ L - optimalCost k σ)) atTop (𝓝 B₀) ∧
      (0 < B₀ ↔ ∀ t ∈ optimalSignals k σ, ∃ x, 0 < jump t x) ∧
      ∀ (L : ℕ → ℝ) (s h : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
        (∀ n, Admissible σ (s n) (h n)) → (∀ n, HasGain (L n) (s n)) → (∀ n, 0 ≤ L n) →
        Tendsto L atTop atTop →
        Tendsto (fun n => L n * (cost k σ (s n) (h n) - gainCost k σ (L n))) atTop (𝓝 0) →
        MemLp u 2 (source σ) →
        Tendsto (fun n => ∫ x, (s n x - u x) ^ 2 ∂source σ) atTop (𝓝 0) →
        ∃ t ∈ optimalSignals k σ, u =ᵐ[source σ] t ∧ gainCoeff k σ t = B₀) ∧
    (k ∈ Icc 0.1998 0.2002 → σ ∈ Icc 4.998 5.002 → ∀ L : ℝ, 0 ≤ L →
      min 0.002 (0.017 / (1 + L)) ≤ gainCost k σ L - optimalCost k σ) := by
  sorry

/-- `e 0 < e 1 < … < e m` divides `[a, b]` into `m` cells of mass `1/m` under the density
`ρ`. -/
structure EqualMassPartition (a b : ℝ) (ρ : ℝ → ℝ) (m : ℕ) (e : ℕ → ℝ) : Prop where
  left : e 0 = a
  right : e m = b
  increasing : ∀ i < m, e i < e (i + 1)
  mass : ∀ i < m, ∫ x in e i..e (i + 1), ρ x = 1 / m

/-- `p` is affine on each closed cell of the partition. -/
def AffineOnCells (m : ℕ) (e : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ i < m, ∀ θ ∈ Icc (0 : ℝ) 1,
    p ((1 - θ) * e i + θ * e (i + 1)) = (1 - θ) * p (e i) + θ * p (e (i + 1))

/-- `p` equals `t` off `[a, b]` and is the least squares projection of `t` onto the
continuous piecewise affine functions on `[a, b]`, with weight `w`. -/
def IsAffineProjection (a b : ℝ) (w t : ℝ → ℝ) (m : ℕ) (e : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ x ∉ Icc a b, p x = t x) ∧ AffineOnCells m e p ∧
  ∀ q, AffineOnCells m e q →
    ∫ x in Icc a b, w x * (t x - p x) ^ 2 ≤ ∫ x in Icc a b, w x * (t x - q x) ^ 2

/-- **Proposition 5.3.** Let `t` be `C³` on `[a, b]` with positive derivative and satisfy the
stationarity condition of the first controller there. Replace `t` on `[a, b]` by its
weighted projection onto continuous piecewise affine functions on `m` cells of equal mass
under `ρ`. With the receiver refitted, the cost changes by
`m^{-4} / 720 ∫ w t''² / ρ⁴ + o(m^{-4})`. Refitting saves only `O(m^{-8})`. -/
theorem affine_projection (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (a b : ℝ) (hab : a < b)
    (t : ℝ → ℝ) (ht : Measurable t) (ht₂ : Integrable (fun x => t x ^ 2) (source σ))
    (ht₃ : ContDiffOn ℝ 3 t (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < derivWithin t (Icc a b) x)
    (hstat : ∀ x ∈ Icc a b,
      2 * k ^ 2 * (t x - x) + deriv (risk (fittedReceiver σ t)) (t x) = 0)
    (ρ : ℝ → ℝ) (hρ : ∀ x ∈ Icc a b, 0 < ρ x) (hρ' : ContinuousOn ρ (Icc a b))
    (hρ₁ : ∫ x in Icc a b, ρ x = 1) :
    let w : ℝ → ℝ := fun x => k ^ 2 * sourceDensity σ x / derivWithin t (Icc a b) x
    (∀ m : ℕ, 0 < m → ∃ e, EqualMassPartition a b ρ m e ∧
      ∃! p, IsAffineProjection a b w t m e p) ∧
    ∀ (m : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (p : ℕ → ℝ → ℝ), Tendsto m atTop atTop →
      (∀ n, 0 < m n) → (∀ n, EqualMassPartition a b ρ (m n) (e n)) →
      (∀ n, IsAffineProjection a b w t (m n) (e n) (p n)) →
      (∀ n, Admissible σ (p n) (fittedReceiver σ t) ∧
        Admissible σ (p n) (fittedReceiver σ (p n))) ∧
      (∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |p n x - t x| ≤ C / (m n : ℝ) ^ 2) ∧
      Tendsto (fun n => (m n : ℝ) ^ 4 *
          (cost k σ (p n) (fittedReceiver σ (p n)) - cost k σ t (fittedReceiver σ t)))
        atTop (𝓝 ((∫ x in Icc a b,
          w x * iteratedDerivWithin 2 t (Icc a b) x ^ 2 / ρ x ^ 4) / 720)) ∧
      ∃ C ≥ 0, ∀ᶠ n in atTop,
        0 ≤ cost k σ (p n) (fittedReceiver σ t) - cost k σ (p n) (fittedReceiver σ (p n)) ∧
        cost k σ (p n) (fittedReceiver σ t) - cost k σ (p n) (fittedReceiver σ (p n)) ≤
          C / (m n : ℝ) ^ 8 := by
  sorry

/-- `s` is affine on every open interval that contains no point of `C`. -/
def AffineOff (C : Finset ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → (∀ x ∈ C, x ∉ Ioo a b) → ∃ u v : ℝ, ∀ x ∈ Ioo a b, s x = u + v * x

/-- The optimal cost `J_m^aff` with at most `m` affine pieces, over signals with the
property `Q`. -/
def affineCost (k σ : ℝ) (Q : (ℝ → ℝ) → Prop) (m : ℕ) : ℝ :=
  sInf {c | ∃ s h, ∃ C : Finset ℝ, Admissible σ s h ∧ AffineOff C s ∧ C.card < m ∧ Q s ∧
    cost k σ s h = c}

/-- The unnormalized density `(k² f t''² / t')^{1/5}` of the cuts. -/
def cutDensity (k σ : ℝ) (t : ℝ → ℝ) (x : ℝ) : ℝ :=
  (k ^ 2 * sourceDensity σ x * deriv (deriv t) x ^ 2 / deriv t x) ^ (1 / 5 : ℝ)

/-- The total mass `W(t)` of the cut density. -/
def cutMass (k σ : ℝ) (t : ℝ → ℝ) : ℝ := ∫ x, cutDensity k σ t x

/-- **Theorem 5.4.** With at most `m` affine pieces, `m⁴` times the excess cost tends to
`W(t)⁵ / 720` for an optimal signal `t` with the least `W`. The limit is unchanged if the
signal must be nondecreasing. It is positive if and only if no affine signal is optimal.
Every mean square limit of signals with cost within `o(m^{-4})` of the constrained optimum
attains the minimum, and if it is positive, the fraction of cuts in each interval tends to
the share of that interval in `W`. -/
theorem affine_pieces (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∀ t ∈ optimalSignals k σ, Integrable (cutDensity k σ t)) ∧
    ∃ W₀ : ℝ, IsLeast (cutMass k σ '' optimalSignals k σ) W₀ ∧
      Tendsto (fun m : ℕ => (m : ℝ) ^ 4 *
        (affineCost k σ (fun _ => True) m - optimalCost k σ)) atTop (𝓝 (W₀ ^ 5 / 720)) ∧
      Tendsto (fun m : ℕ => (m : ℝ) ^ 4 *
        (affineCost k σ Monotone m - optimalCost k σ)) atTop (𝓝 (W₀ ^ 5 / 720)) ∧
      (0 < W₀ ↔ ¬ ∃ (u v : ℝ) (h : ℝ → ℝ), Admissible σ (fun x => u + v * x) h ∧
        cost k σ (fun x => u + v * x) h = optimalCost k σ) ∧
      ∀ (m : ℕ → ℕ) (s h : ℕ → ℝ → ℝ) (C : ℕ → Finset ℝ) (u : ℝ → ℝ),
        (∀ n, Admissible σ (s n) (h n)) → Tendsto m atTop atTop →
        (∀ᶠ n in atTop, AffineOff (C n) (s n) ∧ (C n).card < m n) →
        MemLp u 2 (source σ) →
        Tendsto (fun n => ∫ x, (s n x - u x) ^ 2 ∂source σ) atTop (𝓝 0) →
        Tendsto (fun n => (m n : ℝ) ^ 4 *
          (cost k σ (s n) (h n) - affineCost k σ (fun _ => True) (m n))) atTop (𝓝 0) →
        ∃ t ∈ optimalSignals k σ, u =ᵐ[source σ] t ∧ cutMass k σ t = W₀ ∧
          (0 < W₀ → ∀ I : Set ℝ, OrdConnected I →
            Tendsto (fun n => ((↑(C n) ∩ I : Set ℝ).ncard : ℝ) / m n) atTop
              (𝓝 ((∫ x in I, cutDensity k σ t x) / W₀))) := by
  sorry

end Witsenhausen

end
