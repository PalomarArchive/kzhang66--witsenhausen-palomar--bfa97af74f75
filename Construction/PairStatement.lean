/- Definitions for comparing the all-optimal-pairs conclusion with its
mathematical statement. Only Mathlib is imported. -/
module
public import Mathlib.Probability.Distributions.Gaussian.Real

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
