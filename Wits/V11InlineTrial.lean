/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineCdf

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ : ℝ}
def extensionP (ν : Measure ℝ) (z : ℂ) := (unitFactor:ℂ)*complexZ ν z

theorem entire_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Differentiable ℂ (extensionP ν) ∧
    (∀ y : ℝ, extensionP ν y = (density ν y:ℂ)) ∧
    ∀ z : ℂ, ‖extensionP ν z‖ ≤ gaussianPDFReal 0 1 0*Real.exp (z.im^2/2) := by
  refine ⟨(complexZ_entire ν).const_mul _,fun y => ?_,fun z => ?_⟩
  · rw [extensionP,complexZ_real,density_eq,Complex.ofReal_mul]
  have he : ‖complexZ ν z‖ ≤ Real.exp (z.im^2/2) := by
    have hsimpa := norm_integral_le_of_norm_le_const
      (μ := ν) (.of_forall (complexW_bound z))
    simp only [probReal_univ,mul_one] at hsimpa
    exact hsimpa
  rw [extensionP,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos norm_pos,normalize,
    show W 0 0 = 1 by norm_num [W],mul_one]
  exact mul_le_mul_of_nonneg_left he norm_pos.le

theorem normalization (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    let P := fun y => density ν y / density ν 0
    P 0 = 1 ∧ 0 < P x ∧ post ν x = x + deriv P x / P x ∧
    post ν x = x + deriv (fun y => Real.log (P y)) x := by
  have h0 := density_pos ν 0
  have hn := density_pos ν x
  dsimp only
  have hd := (observation_derivative ν x).div_const (density ν 0)
  have he := (hd.log (div_pos hn h0).ne').deriv
  refine ⟨div_self h0.ne',div_pos hn h0,?_,?_⟩
  · rw [deriv_div_const,div_div_div_cancel_right₀ h0.ne',receiver_quotient ν x]
  rw [he,div_div_div_cancel_right₀ h0.ne',mul_div_cancel_right₀ _ hn.ne']
  ring

theorem strict_floor (hi : Integrable (fun u : ℝ => u^2) ν)
    (hb : Real.sqrt (∫ u, u^2 ∂ν) ≤ 2*σ) (y : ℝ) :
    1/4*Real.exp (-y^2-4*(σ+1)^2) < Real.exp (-((|y|+2*σ)^2)/2) ∧
    Real.exp (-((|y|+2*σ)^2)/2) ≤ density ν y/density ν 0 ∧
    |post ν y-y| ≤ |y|+2*σ := by
  have hσ : 0 ≤ σ := by linarith [Real.sqrt_nonneg (∫ u, u^2 ∂ν)]
  have h1 : Z ν 0 ≤ 1 := by
    have h := integral_mono (Zint ν 0) (integrable_const (1:ℝ)) (fun u => Wle 0 u)
    simpa [Z] using h
  have h2 : -y^2-4*(σ+1)^2 < -((|y|+2*σ)^2)/2 := by
    nlinarith [sq_nonneg (|y|-2*σ),sq_abs y]
  refine ⟨by linarith only [Real.exp_lt_exp.mpr h2,Real.exp_pos (-y^2-4*(σ+1)^2)],?_,?_⟩
  · rw [density_eq,density_eq,mul_div_mul_left _ _ norm_pos.ne',le_div_iff₀ (Zpos ν 0)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans (prior_lower hi hb y)
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi y
  exact (le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)).trans (add_le_add le_rfl hb)
end Inline

end Wits.Gaussian.V11
