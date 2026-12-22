/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteExpTail

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
theorem log_floor (ha : 16 ≤ a) : 2.7 ≤ log a := by
  have h1 : log (2^4) ≤ log a := Real.log_le_log (by norm_num) (by norm_num; exact ha)
  rw [Real.log_pow] at h1
  norm_num at h1
  linarith [Real.log_two_gt_d9]

theorem log_roof (ha : 16 ≤ a) : log a ≤ 3/16*a := by
  have hp : 0 < a := by linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < a/16)
  rw [Real.log_div hp.ne' (by norm_num),show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at h1
  norm_num at h1
  linarith [Real.log_two_lt_d9]

theorem factor : unitFactor < 0.4 := by
  have h := normal_box.2
  norm_num [prec,cHigh] at h
  linarith
end Wits.Gaussian.V13.Fin
