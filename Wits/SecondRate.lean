/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid
public import Wits.CentralFirst

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

theorem core_est (x : ℕ) :
    (core x:ℝ) / (6*(fac:ℝ)^3) ≤ Real.exp (-((x:ℝ)/fac)) := by
  by_cases h : 6*fac^3+3*x^2*fac ≤ 6*x*fac^2+x^3
  · rw [core,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le
  apply le_trans _ (cubic_floor (by positivity))
  rw [core,Nat.cast_sub (le_of_not_ge h)]
  unfold fac
  push_cast
  exact le_of_eq (by ring)

theorem price_floor (u : ℕ) :
    (price u:ℝ)/1000000000 ≤ 0.3989/5.002 * Real.exp (-(((u:ℝ)/100)^2/(2*4.998^2))) := by
  have hq : (price u:ℝ) * (50020*(6*(fac:ℝ)^3)^32) ≤ 3989*10^9*(core (u^2):ℝ)^32 := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_le (3989*10^9*(core (u^2))^32) (50020*(6*fac^3)^32)
  have hf : 0 < (fac:ℝ) := by norm_num [fac]
  apply le_trans (b := 0.3989/5.002 * ((core (u^2):ℝ) / (6*(fac:ℝ)^3))^32)
  · rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pow_le_pow_left₀ (by positivity) (core_est (u^2)) 32).trans
  rw [←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow,fac]
  norm_num
  linarith only [sq_nonneg (u:ℝ)]

theorem grid_density {p : Parameters} (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    {x : ℝ} {j v : ℤ} (h : |100*x-((j:ℝ)+v)| ≤ 2) :
    (mass j v:ℝ)/1000000000 ≤ dens p x := by
  apply (price_floor _).trans
  apply density_floor hs hs'
  have hx : |100*x| ≤ |(j:ℝ)+v|+2 := by
    linarith only [h,abs_sub_abs_le_abs_sub (100*x) ((j:ℝ)+v),le_abs_self (|100*x|-|(j:ℝ)+v|)]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100)] at hx
  rw [←sq_abs x]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simp only [Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Nat.cast_ofNat]
  linarith

end Wits.Gaussian.Second
