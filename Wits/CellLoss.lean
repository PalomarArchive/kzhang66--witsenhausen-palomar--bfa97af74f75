/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Qualitative
public import Wits.Implementation

@[expose] public section
/- Identifying the minimum with the actual dual, and integrating over a cell. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Dual
set_option maxHeartbeats 860000
variable {K : ℝ} {Q T : ℝ → ℝ}

theorem row_dual {x v : ℝ} (hk : 0 < K) (hv : Opt K Q x v) :
    row K Q x v = K*x^2-2*K*Phi K Q x := by
  rw [max_eq hk hv,mul_sub,mul_div_cancel₀ _ (by positivity)]
  unfold row H
  ring

theorem integrable_phi {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hk : 0 < K) (hc : Continuous Q) (hn : ∀ v, 0 ≤ Q v) (ht : ∀ x, Opt K Q x (T x))
    (h2 : Integrable (fun x => x^2) ρ) : Integrable (Phi K Q) ρ := by
  have hm : Measurable T := (mono_choice hk ht).measurable
  have hi : Integrable (fun x => row K Q x (T x)) ρ := by
    apply ((h2.const_mul K).add (integrable_const (Q 0))).mono'
    · apply Measurable.aestronglyMeasurable
      unfold row
      fun_prop
    refine .of_forall fun x => ?_
    have hp : 0 ≤ row K Q x (T x) := add_nonneg (by positivity) (hn _)
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    simpa only [row,zero_sub,neg_sq,Pi.add_apply] using ht x 0
  have he : Phi K Q = fun x => (K*x^2-row K Q x (T x))/(2*K) := by
    funext x
    rw [row_dual hk (ht x),sub_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  exact ((h2.const_mul K).sub hi).div_const _

theorem pooled_dual {ρ : Measure ℝ} [IsFiniteMeasure ρ] {m : ℝ}
    (hk : 0 < K) (hc : Continuous Q) (hn : ∀ v, 0 ≤ Q v)
    (h1 : Integrable (fun x => x) ρ) (h2 : Integrable (fun x => x^2) ρ)
    (hμ : (∫ x, x ∂ρ) = ρ.real univ*m) :
    ∃ v, Opt K Q m v ∧ (∀ w, (∫ x, row K Q x v ∂ρ) ≤ ∫ x, row K Q x w ∂ρ) ∧
      (∫ x, row K Q x v ∂ρ) - (∫ x, sInf (range (row K Q x)) ∂ρ) =
        2*K*((∫ x, Phi K Q x ∂ρ) - ρ.real univ*Phi K Q m) := by
  obtain ⟨T,_,ht⟩ := exists_measurable_best hk hc hn
  have hi := integrable_phi hk hc hn (fun x => (ht x).1) h2
  have he (x : ℝ) : sInf (range (row K Q x)) = K*x^2-2*K*Phi K Q x := by
    rw [← row_dual hk (ht x).1]
    apply IsLeast.csInf_eq
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨w,rfl⟩
    exact (ht x).1 w
  simp_rw [he]
  exact ⟨_,(ht m).1,Cells.pooled _ _ h1 h2 hi hμ (ht m).1 (row_dual hk (ht m).1)⟩
end Wits.Dual

namespace Wits.Gaussian
open Dual
theorem fitted_geometry {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun u => u^2) μ) {K : ℝ} (hk : 0 < K) :
    ∃ T : ℝ → ℝ, Measurable T ∧ (∀ x, Last K (R (post μ)) x (T x)) ∧
      ∀ x, HasDerivWithinAt (Phi K (R (post μ))) (T x) (Ioi x) x := by
  obtain ⟨T,hm,ht,_⟩ := posterior_selector hi hk
  exact ⟨T,hm,ht,right_derivative hk (posterior_risk_cont hi) ht⟩

theorem pooled_fitted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun u => u^2) μ) {K : ℝ} (hk : 0 < K)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] {m : ℝ}
    (h1 : Integrable (fun x => x) ρ) (h2 : Integrable (fun x => x^2) ρ)
    (hμ : (∫ x, x ∂ρ) = ρ.real univ*m) :
    let Q := R (post μ)
    ∃ v, Opt K Q m v ∧ (∀ w, (∫ x, row K Q x v ∂ρ) ≤ ∫ x, row K Q x w ∂ρ) ∧
      (∫ x, row K Q x v ∂ρ) - (∫ x, sInf (range (row K Q x)) ∂ρ) =
        2*K*((∫ x, Phi K Q x ∂ρ) - ρ.real univ*Phi K Q m) :=
  pooled_dual hk (posterior_risk_cont hi) (R_nn _) h1 h2 hμ
end Wits.Gaussian
