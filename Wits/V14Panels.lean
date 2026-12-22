/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14StateUnit
public import Wits.GainMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

structure Panel (l t a b : ℝ) (S : ℝ → ℝ) (C : Finset ℝ) : Prop where
  inc : Monotone S
  left : ∀ x ≤ l, S x = a
  right : ∀ x ≥ t, S x = b
  pieces : ∀ i j : ℝ, l ≤ i → i < j → j ≤ t → inside C i j = ∅ →
    ∃ u v : ℝ, ∀ x ∈ Ioo i j, S x = u+v*x

theorem Panel.mem (h : Panel l t a b S C) (x : ℝ) : S x ∈ Icc a b := by
  constructor
  · exact (h.left _ (min_le_right x l)).symm.le.trans (h.inc (min_le_left _ _))
  · exact (h.inc (le_max_left x t)).trans_eq (h.right _ (le_max_right _ _))

theorem Panel.signal (h : Panel l t a b S C) (p : Parameters) : Signal p S := by
  refine ⟨h.inc.measurable,(integrable_const ((|a|+|b|)^2)).mono' ((h.inc.measurable.pow_const 2).aestronglyMeasurable) (.of_forall fun x => ?_)⟩
  obtain ⟨hx,hy⟩ := h.mem x
  have hz : |S x| ≤ |a|+|b| := abs_le.mpr ⟨by linarith [neg_abs_le a,abs_nonneg b],
    by linarith [le_abs_self b,abs_nonneg a]⟩
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hz 2

def rowGap (p : Parameters) (A B S : ℝ → ℝ) (x : ℝ) :=
  bill p A x (S x) - bill p A x (B x)
def panelLoss (p : Parameters) (A B S : ℝ → ℝ) (x : ℝ) :=
  dens p x * rowGap p A B S x

theorem gap_int (h : Response p A B) (hs : Signal p S) :
    Integrable (rowGap p A B S) p.source ∧ Integrable (panelLoss p A B S) ∧
    (∫ x, panelLoss p A B S x) = p.cost S (p.fit A) - p.cost B (p.fit A) := by
  have h1 := fitted_cross hs h.input
  have h2 := fitted_cross h.output h.input
  have h3 := row_int h1 (p.k^2)
  have h4 := row_int h2 (p.k^2)
  have hg : Integrable (rowGap p A B S) p.source := h3.sub h4
  obtain ⟨hi,he⟩ := Gain.to_density hg
  refine ⟨hg,hi,he.trans ?_⟩
  rw [cost,J_row h1,J_row h2,← integral_sub h3 h4]
  rfl

end Wits.Gaussian.V14
