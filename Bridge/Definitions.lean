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

/-! The definitions of `Challenge.lean`, copied verbatim. -/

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

/-- The switch of `t` at `c` between the values `a < b` is approached by exactly one switch
of `B n` in a neighbourhood of `c`, with its two one-sided values. -/
def ApproachesSwitch (B : ℕ → ℝ → ℝ) (c a b : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y, |y - c| < δ ∧ 0 < jump (B n) y ∧
    (∀ z, |z - c| < δ → 0 < jump (B n) z → z = y) ∧
    |y - c| < ε ∧ |leftValue (B n) y - a| < ε ∧ |B n y - b| < ε

/-! ## Jumps of optimal signals -/

/-- The mean square distance `M_σ(w)` from the state to the lattice `w ℤ`. -/
def latticeError (σ w : ℝ) : ℝ :=
  ∫ x, Metric.infDist x (range fun n : ℤ => w * (n : ℝ)) ^ 2 ∂source σ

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

end Witsenhausen

end
