/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackOrder

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem grid_le (hd : 0 < d) (y : ℝ) : infDist y (grid d) ≤ d/2 := by
  rw [nearest hd]
  exact half_width hd _ _

theorem both (hd : 0 < d) (y u : ℝ) :
    infDist (y+u) (grid d) ≤ infDist y (grid d)+|u| ∧
    infDist (y-u) (grid d) ≤ infDist y (grid d)+|u| ∧
    (infDist (y+u) (grid d) ≤ abs (infDist y (grid d) - |u|) ∨
     infDist (y-u) (grid d) ≤ abs (infDist y (grid d) - |u|)) := by
  let v := lattice d (1/2) y
  have hv : v ∈ grid d := center_membership d y
  have hp : infDist (y+u) (grid d) ≤ |v-y-u| := by
    rw [show v-y-u = v-(y+u) by ring,← Real.dist_eq,dist_comm]
    exact infDist_le_dist_of_mem hv
  have hm : infDist (y-u) (grid d) ≤ |v-y+u| := by
    rw [show v-y+u = v-(y-u) by ring,← Real.dist_eq,dist_comm]
    exact infDist_le_dist_of_mem hv
  rw [nearest hd y]
  change _ ≤ |v-y|+|u| ∧ _ ≤ |v-y|+|u| ∧ (_ ≤ abs (|v-y| - |u|) ∨ _ ≤ abs (|v-y| - |u|))
  refine ⟨hp.trans (abs_sub _ _),hm.trans (abs_add_le _ _),?_⟩
  rcases le_total 0 (v-y) with h1|h1 <;> rcases le_total 0 u with h2|h2
  · rw [abs_of_nonneg h1,abs_of_nonneg h2]; exact .inl hp
  · rw [abs_of_nonneg h1,abs_of_nonpos h2,sub_neg_eq_add];exact .inr hm
  · rw [abs_of_nonpos h1,abs_of_nonneg h2,show -(v-y)-u = -(v-y+u) by ring,abs_neg];exact .inr hm
  · rw [abs_of_nonpos h1,abs_of_nonpos h2,neg_sub_neg,abs_sub_comm];exact .inl hp

theorem couple (hd : 0 < d) (ha : Apart P d) (hu : |u| ≤ h) (hr : Rel P d h x y) :
    (Rel P d h (x+u) (y+u) ∧ Rel P d h (x-u) (y-u)) ∨
    (Rel P d h (x-u) (y+u) ∧ Rel P d h (x+u) (y-u)) := by
  have hp := small_move infDist_nonneg hu hr
  have hm := small_move infDist_nonneg (by rwa [abs_neg] : |-u| ≤ h) hr
  rw [abs_neg,← sub_eq_add_neg] at hm
  obtain ⟨h1,h2,he⟩ := both hd y u
  have hl := large_move ha hr (by linarith [grid_le hd y]) hu
  rcases he with he|he <;> rcases hl with hl|hl
  · exact .inr ⟨Rel.mono hm he,Rel.mono hl h2⟩
  · exact .inl ⟨Rel.mono hp he,Rel.mono hl h2⟩
  · exact .inl ⟨Rel.mono hl h1,Rel.mono hm he⟩
  · exact .inr ⟨Rel.mono hl h1,Rel.mono hp he⟩
end Wits.Gaussian.V13.Fin.Pack
