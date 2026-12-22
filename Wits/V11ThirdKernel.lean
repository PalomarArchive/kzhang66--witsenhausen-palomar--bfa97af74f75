/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11FiniteTest

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def riskDDD (h : ℝ → ℝ) (v y : ℝ) :=
  6*((y-v)*W v y) + 6*(v-h y)*((y-v)^2*W v y-W v y) +
    (v-h y)^2*((y-v)^3*W v y-3*((y-v)*W v y))

theorem cube_exp (t : ℝ) : |t|^3 ≤ 16 * Real.exp (t^2/4) := by
  have h1 : |t| ≤ 2*Real.exp (t^2/8) := by
    nlinarith [Real.add_one_le_exp (t^2/8),sq_nonneg (|t|-2),sq_abs t]
  have h2 : |t|^2 ≤ 8*Real.exp (t^2/8) := by
    nlinarith [Real.add_one_le_exp (t^2/8),sq_abs t]
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  rw [show t^2/4 = t^2/8+t^2/8 by ring,Real.exp_add]
  linarith

theorem kernel_cube (v w y : ℝ) (hw : |w-v| < 1) :
    |y-w|^3 * W w y ≤ 16 * env v y := by
  have hb : |w| ≤ |v|+1 := by
    have h := abs_add_le (w-v) v
    rw [sub_add_cancel] at h
    linarith
  have hs : w^2 ≤ (|v|+1)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have he : Real.exp ((y-w)^2/4) * W w y ≤ env v y := by
    unfold W env
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (y-2*w)]
  apply (mul_le_mul_of_nonneg_right (cube_exp (y-w)) (Wpos w y).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem third_bound {B v w y : ℝ} (hb : 0 ≤ B)
    (hg : ∀ t, |h t| ≤ 2*|t|+B) (hw : |w-v| < 1) :
    ‖riskDDD h w y‖ ≤ 30 * riskMaj B v y := by
  have ht : (w-h y)^2 ≤ major (|v|+1+B) y := by
    apply major_bound (by positivity)
    have h1 := abs_add_le (w-v) v
    rw [sub_add_cancel] at h1
    linarith [abs_sub w (h y), hg y]
  obtain ⟨ha,hb'⟩ := kernel_pair v w y hw
  have he := (Wpos w y).le.trans ha
  have hv : |(y-w)^2*W w y-W w y| ≤ 5*env v y := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wpos w y).le),abs_of_pos (Wpos _ _)]
    linarith [kernel_second v w y hw]
  have hu : |(y-w)^3*W w y - 3*((y-w)*W w y)| ≤ 22*env v y := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_pow,abs_mul 3,abs_mul,abs_of_pos (Wpos _ _),
      abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith [kernel_cube v w y hw]
  have hc : |6*(w-h y)| ≤ 3+3*(w-h y)^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    nlinarith [sq_nonneg (|w-h y|-1),sq_abs (w-h y)]
  rw [Real.norm_eq_abs,riskDDD]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul 6,abs_mul (y-w),abs_of_pos (Wpos w y),abs_of_pos (by norm_num : (0:ℝ)<6),
    abs_mul (6*(w-h y)),abs_mul ((w-h y)^2),abs_of_nonneg (sq_nonneg (w-h y))]
  unfold riskMaj
  linarith only [mul_le_mul hc hv (abs_nonneg _) (by positivity),hb',
    mul_le_mul_of_nonneg_left hu (sq_nonneg (w-h y)),mul_le_mul_of_nonneg_right ht he,
    mul_nonneg (sq_nonneg (w-h y)) he,he]

end Wits.Gaussian.V11
