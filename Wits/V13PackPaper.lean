/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackScale

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
def loss (a : ℝ) := 1-3*tau a/2
def sep (a : ℝ) := 4*a*loss a

theorem choices (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    0 < loss a ∧ loss a ≤ 1 ∧ 2 < sep a ∧ sep a ≤ step a ∧ sep a ≤ 4*a := by
  obtain ⟨ht,ht',h4⟩ := tau_info ha ha2
  have hf : 7/10 ≤ loss a := by unfold loss;linarith
  have hg : loss a ≤ 1 := by unfold loss;linarith
  exact ⟨by linarith,hg,by unfold sep;nlinarith,
    mul_le_mul_of_nonneg_left (by unfold fraction loss;linarith) (by positivity),
    mul_le_of_le_one_right (by positivity) hg⟩

theorem ten (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    1/10 ≤ exp (-(9*(log (a^2))^2/(2*a^2))) := by
  have h₁ : log (a^2) ≤ (7/10)*a := by
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < a/4)
    rw [Real.log_div ha.ne' (by norm_num), show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hl
    rw [Real.log_pow]
    norm_num at hl ⊢
    linarith [(tau_info ha ha2).2.2,Real.log_two_lt_d9]
  have h₂ : 9*(log (a^2))^2/(2*a^2) ≤ log 10 := by
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ)<2^3/10 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hl
    norm_num at hl
    have hh : (2.21:ℝ) ≤ log 10 := by linarith [Real.log_two_gt_d9]
    apply le_trans _ hh
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg a,pow_le_pow_left₀ (by linarith [log_floor ha2]) h₁ 2]
  rw [Real.exp_neg]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr h₂).trans_eq
    (Real.exp_log (by norm_num))) |>.trans_eq (one_div _)
end Wits.Gaussian.V13.Fin.Pack
