/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11AlgebraicGrowth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {f : ℂ → ℂ}

theorem derivative_to_growth (hf : Differentiable ℂ f)
    (hd : polynomialGrowth (deriv f)) : polynomialGrowth f := by
  obtain ⟨N,M,R,hM,hR,h⟩ := hd
  have h0 : (0:ℂ) ∈ Metric.closedBall (0:ℂ) R := by
    simpa using zero_le_one.trans hR
  have hc : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun z => (hf.analyticAt z).deriv.continuousAt
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMaxOn
    (f := fun z => ‖deriv f z‖) ⟨0,h0⟩ hc.norm.continuousOn
  let A := ‖deriv f w‖
  have ha : 0 ≤ A := norm_nonneg _
  refine ⟨N+1,‖f 0‖+(A+M),R,by positivity,hR,?_⟩
  intro z hz
  have hz' := hR.trans hz
  have hp : 1 ≤ ‖z‖^N := one_le_pow₀ hz'
  have h1 : ∀ t ∈ Metric.closedBall (0:ℂ) ‖z‖, ‖deriv f t‖ ≤ (A+M)*‖z‖^N := by
    intro t ht
    have h2 : ‖t‖ ≤ ‖z‖ := by simpa using ht
    rw [add_mul]
    rcases le_total R ‖t‖ with h3|h3
    · exact (h _ h3).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h2 N) hM.le).trans
          (le_add_of_nonneg_left (by positivity)))
    have h4 : ‖deriv f t‖ ≤ A := hw (show t ∈ Metric.closedBall (0:ℂ) R by simpa using h3)
    exact h4.trans ((le_mul_of_one_le_right ha hp).trans (le_add_of_nonneg_right (by positivity)))
  have h2 : ‖f z - f 0‖ ≤ (A+M)*‖z‖^N * ‖z‖ := by
    simpa using (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf t) h1 (x := 0) (y := z) (by simp) (by simp)
  have h3 := norm_le_norm_add_norm_sub (f 0) (f z)
  rw [norm_sub_rev] at h3
  have h4 := le_mul_of_one_le_right (norm_nonneg (f 0)) (one_le_pow₀ (n := N+1) hz')
  rw [pow_succ] at h4 ⊢
  linarith

theorem small_degree {a b : ℝ} {d : ℝ} (h : ∀ t : ℝ, b ≤ t → a*t ≤ d) : a ≤ 0 := by
  by_contra! ha
  have h1 := h (max b ((d:ℝ)/a+1)) (le_max_left _ _)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right b ((d:ℝ)/a+1)) ha.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne',mul_one] at h2
  linarith

end Wits.Gaussian.V11
