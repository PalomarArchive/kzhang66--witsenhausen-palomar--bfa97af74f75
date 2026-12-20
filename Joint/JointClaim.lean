/- A Solution to Witsenhausen's Counterexample, v14
   Theorem 3.1 and the characterization of all optimal pairs.

   This comparison uses the existing formalization. Stage n uses the
   (n+1)-st selected stream. The parameter names supply rational
   approximations for positive precision indices. The accuracy guarantee
   bounds excess cost. The two action limits assert convergence without
   specifying a rate of convergence for the controls.
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace PairStatement

/-- A signal or a receiver, expressed as a real function. -/
abbrev Law := ℝ → ℝ
/-- Binary parameter for a decoded pair. -/
abbrev Stream := ℕ → Bool

/-- Source distribution with standard deviation σ. -/
def source (σ : ℝ) := gaussianReal 0 (⟨σ^2, sq_nonneg _⟩ : NNReal)

/-- The first control is s(x) - x. The second control observes s(x) + z. -/
def admissible (σ : ℝ) (s h : Law) : Prop :=
  Measurable s ∧ Measurable h ∧ Integrable (fun x => (s x - x)^2) (source σ) ∧
    Integrable (fun w : ℝ × ℝ => (s w.1 - h (s w.1 + w.2))^2)
      ((source σ).prod (gaussianReal 0 1))

/-- Expected cost for an admissible pair, with independent standard Gaussian noise. -/
def cost (k σ : ℝ) (s h : Law) : ℝ :=
  k^2 * (∫ x, (s x - x)^2 ∂source σ) +
    ∫ w, (s w.1 - h (s w.1 + w.2))^2 ∂(source σ).prod (gaussianReal 0 1)

/-- Policy pairs modulo the source measure for the signal and Lebesgue measure
for the receiver. -/
def policy (σ : ℝ) (s h : Law) : Set (Law × Law) :=
  {z | z.1 =ᵐ[source σ] s ∧ z.2 =ᵐ[volume] h}

/-- All classes attained by globally optimal admissible pairs. -/
def optima (k σ : ℝ) : Set (Set (Law × Law)) :=
  {c | ∃ s h, admissible σ s h ∧
    (∀ a b, admissible σ a b → cost k σ s h ≤ cost k σ a b) ∧ policy σ s h = c}

/-- Keep the first l bits and pad the rest by zeros. -/
def pad (l : ℕ) (r : Stream) : Stream := fun i => if i < l then r i else false

/-- At every stage n the padded prefix must be within three error units
of every competing prefix. Only the first width n bits enter that test. -/
def surviving (width : ℕ → ℕ) (score : ℕ → Stream → ℝ) : Set Stream :=
  {r | ∀ n t, score n (pad (width n) r) ≤
    score n (pad (width n) t) + 3 * (1/2:ℝ)^(n+4)}

end PairStatement
end

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace PairStatement

def value (k σ : ℝ) : ℝ :=
  sInf {c | ∃ s h, admissible σ s h ∧ c = cost k σ s h}

inductive RationalStep : Law → Prop where
  | base (n : ℕ) (a : ℤ → ℚ) :
      RationalStep (fun x => if |x| ≤ n then (a ⌊x*((n:ℝ)+1)⌋ : ℝ) else 0)
  | update {f : Law} (h : RationalStep f) (x y : ℚ) :
      RationalStep (fun t => if t = x then (y:ℝ) else f t)

def rank (s : Stream) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * rank s n + (s n).toNat

def before (r t : Stream) := ∀ n, rank r n ≤ rank t n

structure Selection (v : ℝ) (F : Stream → ℝ) (seq : ℕ → Stream) (r : Stream) : Prop where
  monotone : ∀ n, before (seq n) (seq (n+1))
  stable : ∀ l, ∀ᶠ n in atTop, pad l (seq n) = pad l r
  minimizes : F r = v
  first : ∀ t, F t = v → before r t

structure ActionLimits (σ : ℝ) (s d : ℕ → Law) (t u : Law) : Prop where
  finite₁ : ∀ n, Integrable (fun x => ((s n x - x) - (t x - x))^2) (source σ)
  finite₂ : ∀ n, Integrable (fun w : ℝ × ℝ =>
    (d n (s n w.1 + w.2) - u (t w.1 + w.2))^2) ((source σ).prod (gaussianReal 0 1))
  first : Tendsto (fun n => ∫ x, ((s n x - x) - (t x - x))^2 ∂source σ)
    atTop (𝓝 0)
  second : Tendsto (fun n => ∫ w, (d n (s n w.1 + w.2) - u (t w.1 + w.2))^2
    ∂(source σ).prod (gaussianReal 0 1)) atTop (𝓝 0)

def stageFor (ε : ℝ) := ⌈Real.logb 2 (1/ε)⌉₊
structure Conclusion (k σ : ℝ) (s d : ℕ → ℝ → ℝ)
    (L U : ℕ → ℚ) (t u : ℝ → ℝ) : Prop where
  stage : ∀ n, RationalStep (s n) ∧ RationalStep (d n) ∧ PairStatement.admissible σ (s n) (d n) ∧
    (L n:ℝ) ≤ (value k σ) ∧ (value k σ) ≤ cost k σ (s n) (d n) ∧
    cost k σ (s n) (d n) ≤ (U n:ℝ) ∧ (U n:ℝ)-L n ≤ (1/2:ℝ)^(n+1)
  accuracy : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → let n := stageFor ε - 1
    cost k σ (s n) (d n) - (value k σ) ≤ ε
  rightAverage : ∀ x : ℝ, ∃ A : ℕ → ℝ,
    (∀ j, Tendsto (fun n => (2:ℝ)^j * (∫ z in x..x+(1/2:ℝ)^j, s n z-z)) atTop (𝓝 (A j))) ∧
    Tendsto A atTop (𝓝 (t x-x))
  receiver : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (u y))
  admissible : PairStatement.admissible σ t u
  optimal : cost k σ t u = (value k σ)
  global : ∀ v g, PairStatement.admissible σ v g → cost k σ t u ≤ cost k σ v g
  actions : ActionLimits σ s d t u
  signal : ∀ x, ContinuousAt t x ∨ (∃ a : ℚ, x = a) → Tendsto (fun n => s n x) atTop (𝓝 (t x))
  localUniform : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |d n y-u y| < ε
  costLimit : Tendsto (fun n => cost k σ (s n) (d n)) atTop (𝓝 (value k σ))

end PairStatement
end

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace PairStatement
set_option autoImplicit false

def names (f : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → |(f n:ℝ) - x| ≤ (1/2:ℝ)^n

structure Record where
  dims : ℕ → ℕ
  score : ℕ → Stream → ℝ
  objective : Stream → ℝ
  seq : ℕ → Stream
  first : ℕ → ℚ → ℚ
  second : ℕ → ℚ → ℚ
  signal : ℕ → Law
  receiver : ℕ → Law
  lower : ℕ → ℚ
  upper : ℕ → ℚ
  T : Stream → Law
  d : Stream → Law

namespace Record
variable (w : Record)
def width (n : ℕ) := 2 * (w.dims n)^2
def atPrefix (n : ℕ) (s : Stream) : ℝ := w.score n (pad (w.width n) s)
def eligible (n : ℕ) (s : Stream) : Prop :=
  pad (w.width n) s = s ∧
  (∀ t, w.atPrefix n s ≤ w.atPrefix n t + 3*(1/2:ℝ)^(n+4)) ∧
  before (w.seq n) s

/-- All numerical scores are rational on the finite prefix set. The next
prefix is the least eligible prefix in the nondecreasing order rule.
No prior bits are required to stay fixed until their stabilization time. -/
structure Scan : Prop where
  growth : StrictMono w.dims
  linear : ∃ C : ℕ, ∀ n, w.dims n ≤ C*(n+1)
  rational : ∀ n s, ∃ z : ℚ, (z:ℝ) = w.atPrefix n s
  uniform : ∀ n s, |w.atPrefix n s - w.objective s| ≤ (1/2:ℝ)^(n+4)/2
  zero : w.seq 0 = fun _ => false
  pick : ∀ n, w.eligible n (w.seq (n+1)) ∧ ∀ t, w.eligible n t → before (w.seq (n+1)) t
  endpoints : ∀ n, ∃ s, (∀ t, w.atPrefix n s ≤ w.atPrefix n t) ∧
    (w.lower n:ℝ) = w.atPrefix n s - (1/2:ℝ)^(n+4)/2 ∧
    (w.upper n:ℝ) = w.atPrefix n s + 7*(1/2:ℝ)^(n+4)/2

def output (k σ : ℝ) : Prop :=
  (∀ n x y, (w.first n x:ℝ) = w.signal n x ∧ (w.second n y:ℝ) = w.receiver n y) ∧
  (∀ n s d, admissible σ s d → (w.lower n:ℝ) ≤ cost k σ s d) ∧
  (∀ n, ∃ t, w.eligible n t) ∧
  ∃ r, Tendsto w.seq atTop (𝓝 r) ∧ Selection (value k σ) w.objective w.seq r ∧
    Conclusion k σ w.signal w.receiver w.lower w.upper (w.T r) (w.d r)

def joint (k σ : ℝ) : Prop :=
  w.Scan ∧ w.output k σ ∧
  {s | ∀ t, w.objective s ≤ w.objective t} = surviving w.width w.score ∧
  optima k σ = (fun s => policy σ (w.T s) (w.d s)) '' surviving w.width w.score
end Record
end PairStatement
end

@[expose] public section
noncomputable section
namespace PairStatement

abbrev Construction := (k σ : ℝ) → 0 < k → 0 < σ →
  (f g : ℕ → ℚ) → names f k → names g σ → Record

/-- One construction supplies the finite sequence, its optimal limit,
and all the optimal policy classes through the same prefix tests. -/
def JointClaim (A : Construction) : Prop :=
  ∀ (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : names f k) (hg : names g σ),
    (A k σ hk hs f g hf hg).joint k σ
end PairStatement
end
