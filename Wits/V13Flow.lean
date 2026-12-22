/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Envelope

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def diffInd (a b t : ℝ) := (if a ≤ t then (1:ℝ) else 0)-(if b ≤ t then 1 else 0)
def flux (p : Parameters) (B U : ℝ → ℝ) (z : ℝ × ℝ) :=
  (state p B z.2-z.1)*diffInd (B z.1) (U z.1) z.2

theorem forward (f : ℝ → ℝ) (h : a ≤ b) :
    (fun v => f v*diffInd a b v) = (Ico a b).indicator f := by
  funext v
  by_cases h₁ : a ≤ v
  · by_cases h₂ : b ≤ v
    · simp [diffInd,h₁,h₂,not_lt.mpr h₂]
    simp [diffInd,h₁,h₂,lt_of_not_ge h₂]
  simp [diffInd,h₁,show ¬ b ≤ v from fun e => h₁ (h.trans e)]

theorem directed (hf : Continuous F) (a b : ℝ) :
    Integrable (fun v => F v*diffInd a b v) ∧
    (∫ v, F v*diffInd a b v) = ∫ v in a..b, F v := by
  have hh {a b : ℝ} (hab : a ≤ b) : Integrable (fun v => F v*diffInd a b v) ∧
      (∫ v, F v*diffInd a b v) = ∫ v in a..b, F v := by
    rw [forward F hab]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr
      (hf.integrableOn_Icc.mono_set Ico_subset_Icc_self),?_⟩
    rw [integral_indicator measurableSet_Ico,intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_set Ico_ae_eq_Ioc
  rcases le_total a b with h|h
  · exact hh h
  have he : (fun v => F v*diffInd a b v) = fun v => -(F v*diffInd b a v) := by
    funext v
    simp only [diffInd,← mul_neg,neg_sub]
  rw [he,integral_neg,(hh h).2,intervalIntegral.integral_symm b a]
  exact ⟨(hh h).1.neg,rfl⟩

namespace Response
variable (h : Response p A B)
include h
theorem flux_nn (U : ℝ → ℝ) (x v : ℝ) : 0 ≤ flux p B U (x,v) := by
  simp only [flux,diffInd]
  by_cases h₁ : B x ≤ v
  · have he := (h.state_at x).symm.le.trans (h.state_mono h₁)
    rw [if_pos h₁]
    split <;> linarith only [he]
  have he := (h.state_mono (le_of_not_ge h₁)).trans_eq (h.state_at x)
  rw [if_neg h₁]
  split <;> linarith only [he]

theorem flux_meas (hu : Signal p U) : Measurable (flux p B U) := by
  have hm := h.output.1
  have hs := hu.1
  have hc := h.state_cont.measurable
  unfold flux diffInd
  exact (hc.comp measurable_snd |>.sub measurable_fst).mul
    ((measurable_const.ite (measurableSet_le (hm.comp measurable_fst) measurable_snd)
      measurable_const).sub
    (measurable_const.ite (measurableSet_le (hs.comp measurable_fst) measurable_snd)
      measurable_const))

theorem section_int (U : ℝ → ℝ) (x : ℝ) :
    Integrable (fun v => flux p B U (x,v)) ∧
    (∫ v, flux p B U (x,v)) = ∫ w in B x..U x, state p B w-x :=
  directed (F := fun w => state p B w-x) (h.state_cont.sub continuous_const) (B x) (U x)

theorem point_loss (U : ℝ → ℝ) (x : ℝ) :
    row (p.k^2) (R (p.fit A)) x (U x)-row (p.k^2) (R (p.fit A)) x (B x) =
      defect p A (U x) + 2*p.k^2*(∫ v, flux p B U (x,v)) := by
  rw [(h.section_int U x).2,h.split]
end Response
end Refit

end Wits.Gaussian.V13
