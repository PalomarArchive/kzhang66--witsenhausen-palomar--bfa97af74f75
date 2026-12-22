/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14StateCuts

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

theorem whole_unit (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    {hf : (discontinuities B r).Finite}
    (hl : l < t) (hi : Icc l t ⊆ Icc (-r) r)
    (he : inside (stateCuts p q r B hf) l t = ∅) :
    Cell p A B (rightLim B l) (leftLim B t) ∧
      ∃ j : ℤ, Icc (rightLim B l) (leftLim B t) ⊆ Icc (j:ℝ) (j+1:ℝ) := by
  have hh (x : ℝ) (hx : x ∈ Ioo l t) : ContinuousAt B x := by
    by_contra hno
    exact no_cut he hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr
      ⟨hi (Ioo_subset_Icc_self hx),hno⟩))
  refine ⟨occupied h (trace_between h hl) (continuous_span h hh),⌊rightLim B l⌋,
    Icc_subset_Icc (Int.floor_le _) ?_⟩
  by_contra! hn
  let j := ⌊rightLim B l⌋+1
  have hj : (j:ℝ) = (⌊rightLim B l⌋:ℝ)+1 := by unfold j;push_cast;rfl
  have hs := interior_state h (v := j) (by rw [hj];exact ⟨Int.lt_floor_add_one _,hn⟩)
  exact no_cut he hs (Finset.mem_union_right _ (grid_hit h hm (hi (Ioo_subset_Icc_self hs))))

theorem span_mass (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    {hf : (discontinuities B r).Finite}
    (hl : l < t) (hi : Icc l t ⊆ Icc (-r) r)
    (he : inside (stateCuts p q r B hf) l t = ∅) :
    0 < bandCum p q (leftLim B t) - bandCum p q (rightLim B l) := by
  obtain ⟨hc,j,hj⟩ := whole_unit h hm hl hi he
  rw [cum_unit p q (hj (left_mem_Icc.mpr hc.ab.le)).1 hc.ab.le
    (hj (right_mem_Icc.mpr hc.ab.le)).2]
  exact mul_pos (band_pos p ((Real.sqrt_nonneg _).trans hm) _) (sub_pos.mpr hc.ab)

end Wits.Gaussian.V14
