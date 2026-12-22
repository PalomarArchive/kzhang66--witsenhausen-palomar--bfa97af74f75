/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Flow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
namespace Response
variable (h : Response p A B)
include h
theorem defect_int (hu : Signal p U) :
    Integrable (fun x => defect p A (U x)) p.source := by
  have hi := (row_int (fitted_cross hu h.input) (p.k^2)).sub
    (row_int (fitted_cross h.output h.input) (p.k^2))
  apply hi.mono' (h.defect_cont.measurable.comp hu.1).aestronglyMeasurable
  filter_upwards with x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (h.defect_nn _),Pi.sub_apply,h.point_loss]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (integral_nonneg (h.flux_nn U x)))

theorem flux_int (hu : Signal p U) : Integrable (flux p B U) (p.source.prod volume) := by
  rw [integrable_prod_iff (h.flux_meas hu).aestronglyMeasurable]
  refine ⟨.of_forall fun x => (h.section_int U x).1,?_⟩
  have hi := (row_int (fitted_cross hu h.input) (p.k^2)).sub
    (row_int (fitted_cross h.output h.input) (p.k^2))
  apply ((hi.sub (h.defect_int hu)).div_const (2*p.k^2)).congr
  filter_upwards with x
  simp only [Pi.sub_apply,Pi.div_apply,Real.norm_eq_abs,abs_of_nonneg (h.flux_nn U x _)]
  rw [h.point_loss,add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos two_pos p.Kpos).ne']

theorem integrated (hu : Signal p U) :
    loss p A B U = (∫ x, defect p A (U x) ∂p.source) +
    2*p.k^2*(∫ v, ∫ x, flux p B U (x,v) ∂p.source) := by
  have ht := fitted_cross hu h.input
  have hb := fitted_cross h.output h.input
  have hi := h.flux_int hu
  rw [loss,cost,J_row ht,J_row hb,← integral_sub (row_int ht _) (row_int hb _),
    ← integral_prod_symm _ hi,integral_prod _ hi,← integral_const_mul,
    ← integral_add (h.defect_int hu) (hi.integral_prod_left.const_mul _)]
  exact integral_congr_ae (.of_forall (h.point_loss U))
end Response
end Refit

end Wits.Gaussian.V13
