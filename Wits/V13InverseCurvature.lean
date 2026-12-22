/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseThird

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

theorem coordinate_second (h : Response p A B) (v : ℝ) :
    deriv (deriv (coord p A)) v = deriv (deriv (deriv (R (p.fit A)))) v/(2*p.k^2) := by
  have hf : deriv (coord p A) = fun v => 1+deriv (deriv (R (p.fit A))) v/(2*p.k^2) := by
    funext x
    exact ((hasDerivAt_id' x).add ((smooth h x).deriv.differentiableAt.hasDerivAt.div_const _)).deriv
  rw [hf]
  exact ((((smooth h v).deriv.deriv.differentiableAt.hasDerivAt).div_const _).const_add _).deriv

theorem C2_nonnegative (p : Parameters) (hq : 0 ≤ q) : 0 ≤ C2 p q := by
  exact mul_nonneg (by positivity) (integral_nonneg fun z => by unfold major3 U3; positivity)

theorem curvature (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q) (v : ℝ) :
    |deriv (deriv (coord p A)) v| ≤ C2 p q*(1+|v|)^2 := by
  have hg := (input_bounds h hm).2.2.1
  have hq := (Real.sqrt_nonneg _).trans hm
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit A) := post_cont _
  rw [coordinate_second h,cubic_integral hc hq hg,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*p.k^2)]
  have hl : |∫ z, cubic (p.fit A) v (v+z) ∂noise| ≤
      ∫ z, (1+|v|)^2*major3 q z ∂noise := by
    apply (abs_integral_le_integral_abs).trans
    exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((major3_int q).const_mul _) (.of_forall (cubic_bound hq hg v))
  rw [integral_const_mul] at hl
  exact (div_le_div_of_nonneg_right hl (by positivity)).trans_eq (by unfold C2;ring)
end Inverse

end Wits.Gaussian.V13
