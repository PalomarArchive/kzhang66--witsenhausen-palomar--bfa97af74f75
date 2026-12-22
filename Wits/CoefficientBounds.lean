/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointSeries
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
/- Appendix C, L1033–1039. Keep exact numeric constants for the
   continuous and discrete bounds, including the discontinuous floor. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search
set_option maxHeartbeats 900000

theorem exp_weight {t m : ℝ} (ht : 0 < t) {n : ℕ}
    (h : (n:ℝ)*t^2 ≤ 16*m^2) :
    t^n ≤ Real.exp (8*m^2/Real.exp 1) := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < t^2 / Real.exp 1 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hh
  norm_num at hh
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_exp]
  have hb : 2*Real.log t ≤ t^2/Real.exp 1 := by linarith
  have hc := mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.exp_pos 1)).mp hb)
    (Nat.cast_nonneg (α := ℝ) n)
  rw [le_div_iff₀ (Real.exp_pos _)]
  linarith

theorem exp_dyadic {m : ℕ} (hm : 0 < m) :
    Real.exp (8*(m:ℝ)^2/Real.exp 1) < (2:ℝ)^(5*m^2) := by
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp,Real.log_pow,div_lt_iff₀ (Real.exp_pos _)]
  push_cast
  have he : (27:ℝ)/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb : 8 < 5 * Real.log 2 * Real.exp 1 := by
    nlinarith [mul_le_mul hl he (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  linarith [mul_lt_mul_of_pos_right hb (show 0 < (m:ℝ)^2 by positivity)]

theorem lower_sqrt {n : ℕ} (hn : 0 < n) :
    (n:ℝ) ≤ 4*(Nat.sqrt n:ℝ)^2 := by
  have h1 := Nat.sqrt_pos.mpr hn
  have h2 := Nat.lt_succ_sqrt n
  have he : n ≤ 4*(Nat.sqrt n)^2 := by
    calc
      _ ≤ (Nat.sqrt n + 1)*(Nat.sqrt n + 1) := h2.le
      _ ≤ (2*Nat.sqrt n)*(2*Nat.sqrt n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  exact_mod_cast he

theorem majorant {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    weight n * (m:ℝ)^n < (2:ℝ)^(5*m^2) := by
  have hs := Nat.sqrt_pos.mpr hn
  rw [weight,← mul_pow]
  apply lt_of_le_of_lt (exp_weight (by positivity) ?_) (exp_dyadic hm)
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (lower_sqrt hn) (sq_nonneg (m:ℝ))]

theorem tail_weight {m n : ℕ} (hm : 0 < m) (hn : 100*m^2 < n) :
    weight n * (m:ℝ)^n ≤ (1/2:ℝ)^n := by
  have h : 4*m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
  have h1 : 4*(m:ℝ) ≤ (Nat.sqrt n:ℝ) := by exact_mod_cast h
  have hs := Nat.sqrt_pos.mpr (show 0 < n by omega)
  rw [weight,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem tail_sum (N : ℕ) :
    HasSum (fun i : ℕ => ((i+(N+1):ℕ):ℝ)*(1/2:ℝ)^(i+(N+1)))
      (((N:ℝ)+2)*(1/2:ℝ)^N) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)
  have h2 := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    ((N:ℝ)+1)
  convert (h1.add h2).mul_right ((1/2:ℝ)^(N+1)) using 1
  · funext i
    push_cast
    rw [pow_add _ i]
    ring
  rw [pow_succ]
  ring
end Wits.Gaussian.Cutoff
