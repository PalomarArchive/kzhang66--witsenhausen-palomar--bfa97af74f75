/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Entire
public import Wits.DensityLimits
public import Wits.V11SwapAverage

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
open Transfer
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/- v11a lines 126–130. No moment, continuity or injectivity hypothesis on the signal. -/
theorem analytic_Z (y : ℝ) : AnalyticAt ℝ (Z μ) y := by
  have h : AnalyticAt ℝ (complexZ μ) (Complex.ofRealCLM y) :=
    ((complexZ_entire μ).analyticAt (y:ℂ)).restrictScalars
  have he : Z μ = Complex.reCLM ∘ complexZ μ ∘ Complex.ofRealCLM := by
    funext v
    exact (congrArg Complex.re (complexZ_real μ v)).symm
  rw [he]
  exact (Complex.reCLM.analyticAt _).comp (h.comp (Complex.ofRealCLM.analyticAt _))

theorem observation_positive (y : ℝ) : 0 < density μ y := density_pos μ y

theorem observation_analytic (y : ℝ) : AnalyticAt ℝ (density μ) y := by
  rw [show density μ = fun x => unitFactor * Z μ x from funext (density_eq μ)]
  exact analyticAt_const.mul (analytic_Z μ y)

theorem observation_derivative (y : ℝ) :
    HasDerivAt (density μ) ((post μ y-y)*density μ y) y := by
  rw [show density μ = fun x => unitFactor * Z μ x from funext (density_eq μ)]
  convert (Zderiv μ y).const_mul unitFactor using 1
  unfold post
  have h := (Zpos μ y).ne'
  field_simp

theorem receiver_quotient (y : ℝ) : post μ y = y + deriv (density μ) y / density μ y := by
  rw [(observation_derivative μ y).deriv,mul_div_cancel_right₀ _ (observation_positive μ y).ne']
  ring

theorem receiver_log_derivative (y : ℝ) :
    post μ y = y + deriv (fun t => Real.log (density μ t)) y := by
  rw [((observation_derivative μ y).log (observation_positive μ y).ne').deriv,
    mul_div_cancel_right₀ _ (observation_positive μ y).ne']
  ring

theorem receiver_analytic (y : ℝ) : AnalyticAt ℝ (post μ) y := by
  have he : post μ = fun t => t + deriv (density μ) t / density μ t := funext (receiver_quotient μ)
  rw [he]
  have ha := observation_analytic μ y
  exact analyticAt_id.add (ha.deriv.div ha (observation_positive μ y).ne')
end Inline

end Wits.Gaussian.V11
