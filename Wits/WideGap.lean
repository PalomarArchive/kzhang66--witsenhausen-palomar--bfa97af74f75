/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideRisk

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def spacing (a : ℝ) := 4-6*(Real.log (a^2)/a^2)
theorem small_log : Tendsto (fun u : ℝ => Real.log u/u) atTop (𝓝 0) := by
  apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp only [Function.comp_apply,pow_one,Real.exp_neg,Real.exp_log hu,div_eq_mul_inv]
theorem spacing_limit : Tendsto spacing atTop (𝓝 4) := by
  have h := (tendsto_const_nhds (x := (4:ℝ))).sub
    ((small_log.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul 6)
  rw [mul_zero,sub_zero] at h
  exact h

theorem pdf_lower (ha : 1 ≤ a) (hl' : Real.log (a^2)/a^2 ≤ 2/9) :
    unitFactor*K a*a^10 ≤ bell (spacing a*a/2) := by
  have hp : 0 < a := by linarith
  have hh : 0 ≤ Real.log (a^2) := Real.log_nonneg (one_le_pow₀ ha)
  have he : -(2*a^2)+5*Real.log (a^2) ≤ -((spacing a*a/2)^2/2) := by
    have he : -((spacing a*a/2)^2/2) =
        -(2*a^2)+5*Real.log (a^2)+Real.log (a^2)*(1-9/2*(Real.log (a^2)/a^2)) := by
      unfold spacing
      generalize Real.log (a^2) = u
      field_simp
      ring
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg hh (by linarith only [hl']))
  have hx := Real.exp_le_exp.mpr he
  rw [Real.exp_add, show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log
    (by positivity : 0 < a^2),← pow_mul,show (2*5:ℕ)=10 by decide] at hx
  rw [bell_eq,Quad.shape,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx norm_pos.le

end Wits.Gaussian.Wide
