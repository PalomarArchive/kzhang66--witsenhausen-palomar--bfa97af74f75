/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseTilt

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

theorem eighth (h : ∀ x, AnalyticAt ℝ F x) (hab : a < b) (hq : 0 ≤ q)
    (hh : ∀ v ∈ Icc a b, |deriv (deriv F) v| ≤ q) (hv : v ∈ Icc a b) :
    |secant a b (F a) (F b) v-F v| ≤ q*(b-a)^2/8 := by
  have he := tilt h hab (fun x hx => (abs_le.mp (hh x hx)).1) hv
  have hh' : ∀ v ∈ Icc a b, -q ≤ deriv (deriv (fun x => -F x)) v := by
    intro v hv
    have e : deriv (fun x => -F x) = fun x => -deriv F x :=
      funext fun x => ((h x).differentiableAt.hasDerivAt.fun_neg).deriv
    rw [e,((h v).deriv.differentiableAt.hasDerivAt.fun_neg).deriv]
    exact neg_le_neg (abs_le.mp (hh v hv)).2
  have he' := tilt (F := fun x => -F x) (fun x => (h x).fun_neg) hab hh' hv
  rw [show secant a b (-F a) (-F b) v = -secant a b (F a) (F b) v by unfold secant; ring] at he'
  have h1 : q/2*(v-a)*(b-v) ≤ q*(b-a)^2/8 := by
    linarith only [mul_nonneg hq (sq_nonneg (2*v-a-b))]
  rw [abs_le]
  constructor <;> linarith only [he,he',h1]
end Inverse

end Wits.Gaussian.V13
