/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackPaper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
theorem exp_choices (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    exp (-(sep a)^2/8) = Wide.K a*(a^2)^6*exp (-(9*(log (a^2))^2/(2*a^2))) ∧
    Wide.K a*(a^2)^6/10 ≤ exp (-(sep a)^2/8) := by
  have he : exp (-(sep a)^2/8) = Wide.K a*(a^2)^6*exp (-(9*(log (a^2))^2/(2*a^2))) := by
    have hh : (a^2)^6 = exp (↑(6:ℕ)*log (a^2)) := by
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    rw [hh,Wide.K,← Real.exp_add,← Real.exp_add]
    congr 1
    unfold sep loss tau
    generalize log (a^2) = u
    norm_num
    field_simp
    ring
  have hk : 0 < Wide.K a := Real.exp_pos _
  exact ⟨he,by rw [he];linarith only [mul_le_mul_of_nonneg_left (ten ha ha2) (show 0 ≤ Wide.K a*(a^2)^6 by positivity)]⟩

theorem sep_tail (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    Wide.K a*(sep a)^2 < bell (sep a/2)/sep a ∧
    bell (sep a/2)/sep a ≤ TableBound.Q (sep a/2) := by
  obtain ⟨_,_,hd,h4,_⟩ := choices ha ha2
  have ht : 0 < sep a := by linarith
  have hk : 0 < Wide.K a := Real.exp_pos _
  have hc : 0.3 < unitFactor := by
    have hh := normal_box.1
    norm_num [prec,cLow] at hh
    linarith
  have hu : 64 < unitFactor*a^5 := by
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (tau_info ha ha2).2.2 5
    linarith only [hv,mul_lt_mul_of_pos_right hc (by positivity : 0 < a^5)]
  refine ⟨(lt_div_iff₀ ht).mpr ?_,(div_le_iff₀ ht).mpr ((tail_ge hd.le).trans_eq (mul_comm _ _))⟩
  calc
    _ = Wide.K a*(sep a)^3 := by ring
    _ ≤ Wide.K a*(4*a)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le
        (choices ha ha2).2.2.2.2 3) hk.le
    _ < unitFactor*Wide.K a*a^8 := by
      linarith only [mul_lt_mul_of_pos_right hu (by positivity : 0 < Wide.K a*a^3)]
    _ ≤ bell (step a/2) := decay_step ha ha2
    _ ≤ bell (sep a/2) := by
      rw [bell_eq,bell_eq,Quad.shape,Quad.shape]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) norm_pos.le
end Wits.Gaussian.V13.Fin.Pack
