/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

theorem L_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (L μ) := by
  have hc := (post_cont μ).measurable
  have hd : Measurable (deriv (post μ)) := measurable_deriv _
  unfold L scoreL sc;fun_prop

theorem sc_sq (h : prior μ B) (g : prior ν B) (y : ℝ) :
    (post ν y-post μ y)^2 ≤ cap B*size y := by
  have hb := sq_le_sq.mpr (show |post μ y-y| ≤ abs (|y|+B) from
    ((score_cap h y).1.trans (le_abs_self _)))
  have hg := sq_le_sq.mpr (show |post ν y-y| ≤ abs (|y|+B) from
    ((score_cap g y).1.trans (le_abs_self _)))
  unfold cap size
  linarith [sq_nonneg (post μ y+post ν y-2*y),sq_nonneg (|y|-B),sq_abs y,
    sq_nonneg y,mul_nonneg (sq_nonneg B) (sq_nonneg y)]

theorem lit (h : prior μ B) (g : prior ν B) :
    Integrable (fun y => (L ν y-L μ y)*density μ y) := by
  apply ((mass_int h).1.const_mul (cap B)).mono'
    (((L_meas ν).sub (L_meas μ)).mul (dct μ).measurable).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,Pi.mul_apply,Pi.sub_apply,abs_mul,abs_of_pos (density_pos μ y),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (L_delta h g y) (density_pos μ y).le

theorem sit (h : prior μ B) (g : prior ν B) :
    Integrable (fun y => (post ν y-post μ y)^2*density μ y) := by
  apply ((mass_int h).1.const_mul (cap B)).mono'
    (by apply Continuous.aestronglyMeasurable
        exact (((post_cont ν).sub (post_cont μ)).pow 2).mul (dct μ))
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (density_pos μ y).le),
    ←mul_assoc]
  exact mul_le_mul_of_nonneg_right (sc_sq h g y) (density_pos μ y).le

theorem stein (h : prior μ B) (g : prior ν B) :
    (∫ y, (post ν y-post μ y)^2*density μ y) = ∫ y, (L ν y-L μ y)*density μ y := by
  have hf : Integrable (fun y => 2*density μ y*(sc ν y-sc μ y)) := by
    apply ((mass_int h).1.const_mul (1+cap B)).mono'
    · apply Continuous.aestronglyMeasurable
      exact (continuous_const.mul (dct μ)).mul
        (((post_cont ν).sub continuous_id).sub ((post_cont μ).sub continuous_id))
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos (by norm_num) (density_pos μ y)),
      show sc ν y-sc μ y = post ν y-post μ y by unfold sc;ring]
    have he : 2*|post ν y-post μ y| ≤ (1+cap B)*size y := by
      have ht : 1 ≤ size y := by unfold size;linarith [sq_nonneg y]
      linarith [sc_sq h g y,sq_abs (post ν y-post μ y),sq_nonneg (|post ν y-post μ y|-1)]
    linarith only [mul_le_mul_of_nonneg_right he (density_pos μ y).le]
  have hd (y : ℝ) : HasDerivAt (fun x => 2*density μ x*(sc ν x-sc μ x))
      ((L ν y-L μ y)*density μ y - (post ν y-post μ y)^2*density μ y) y := by
    convert! ((dens_D μ y).const_mul 2).mul ((sc_D ν y).sub (sc_D μ y)) using 1
    unfold L sc scoreL;simp only [Pi.sub_apply];ring
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((lit h g).sub (sit h g)) hf
  rw [integral_sub (lit h g) (sit h g)] at he
  exact (sub_eq_zero.mp he).symm

end Wits.Gaussian.Observe
