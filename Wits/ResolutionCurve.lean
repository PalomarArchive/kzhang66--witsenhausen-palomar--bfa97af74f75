/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralCurvature
public import Wits.RemoteLog
public import Wits.CellLoss

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {S h : ℝ → ℝ} {B C v : ℝ}

theorem second_cap (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hv : 3*|v|+B ≤ C) :
    deriv (deriv (R h)) v ≤ 2*(13+C^2) := by
  obtain ⟨hi,he⟩ := second_formula hc hb hg v
  have hm2 : (∫ z : ℝ, z^2 ∂noise) = 1 := unit_second.2
  have hm4 : (∫ z : ℝ, z^4 ∂noise) = 3 := by
    rw [noise_rec 2,hm2];norm_num
  have h1 := Remote.centered_noise.1.const_mul (4*(v-h v))
  have h2 := (noise_int 2).const_mul (2*C^2)
  have h4 := (noise_int 4).const_mul (8:ℝ)
  have H : (∫ z, second h v (v+z) ∂noise) ≤ ∫ z, 2 + 4*(v-h v)*z +
      2*C^2*z^2 + 8*z^4 ∂noise := by
    apply integral_mono hi (((integrable_const 2).add h1).add h2 |>.add h4)
    intro z
    simp only [Pi.add_apply,second,add_sub_cancel_left]
    have hneg : z*(v-h (v+z)) ≤ z*(v-h v) := by
      rcases le_total 0 z with hz|hz
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm (by linarith)) _) hz
      exact mul_le_mul_of_nonpos_left (sub_le_sub_left (hm (by linarith)) _) hz
    have h3 : |v-h (v+z)| ≤ C+2*|z| := by
      linarith only [abs_sub v (h (v+z)),hg (v+z),abs_add_le v z,hv]
    have h5 : (v-h (v+z))^2 ≤ 2*C^2+8*z^2 := by
      nlinarith only [sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2,
        sq_nonneg (C-2*|z|),sq_abs z]
    linarith only [hneg,mul_le_mul_of_nonneg_left h5 (sq_nonneg z),sq_nonneg (v-h (v+z))]
  have ia : Integrable (fun z => 2+4*(v-h v)*z) noise := (integrable_const 2).add h1
  have ib : Integrable (fun z => 2+4*(v-h v)*z+2*C^2*z^2) noise := ia.add h2
  rw [integral_add ib h4,
      integral_add ia h2,integral_add (integrable_const 2) h1,
      integral_const,integral_const_mul,integral_const_mul,integral_const_mul,
      Remote.centered_noise.2,hm4,hm2] at H
  simp only [probReal_univ,one_smul,mul_zero] at H
  rw [he.deriv]
  linarith

end Wits.Gaussian.Resolution
