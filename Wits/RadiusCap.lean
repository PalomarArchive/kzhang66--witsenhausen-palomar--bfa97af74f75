/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalCutoffs

@[expose] public section
/- The dyadic cutoff for the receiver part uses the same exponent as
   the two Gaussian tail bounds. -/
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 2000000

theorem combined_exp (σ : ℚ) (m : ℕ) :
    (2:ℝ)^(5*m^2)*(1/2:ℝ)^(gridN m)*Real.exp ((m:ℝ)^2) ≤ decayQ σ m := by
  have hx : (2:ℝ)^(5*m^2) = Real.exp (((5*m^2:ℕ):ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [hx,decayQ_cast,pow_decay,pow_decay,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,gridN]
  push_cast
  have hi : (exponentQ σ m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast exp_small σ m
  have hl := Real.log_two_gt_d9
  linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ Real.log 2 by linarith),
    mul_le_mul_of_nonneg_right hl.le (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]

theorem rConstant_ok (σ : ℚ) :
    2*scale σ*(4*Real.exp (4*((σ:ℝ)+1)^2)) ≤ (rConstant σ:ℝ) := by
  have h1 := exponential_upper (show 2*(σ:ℝ)^2 ≤ (⌈sExp σ⌉₊:ℝ) by
    unfold sExp;exact_mod_cast Nat.le_ceil (2*σ^(2:ℕ)))
  have h2 := exponential_upper (show 4*((σ:ℝ)+1)^2 ≤ (⌈4*(σ+1)^2⌉₊:ℝ) by
    exact_mod_cast Nat.le_ceil (4*(σ+1)^(2:ℕ)))
  unfold rConstant scale
  push_cast
  gcongr

theorem rBudget_ok {σ : ℚ} (hs : 0 < σ) (m : ℕ) :
    costTest σ m ≤ (rBudget σ m:ℝ)*decayQ σ m := by
  have hc := combined_exp σ m
  have hc' : (1/2:ℝ)^(gridN m)*Real.exp ((m:ℝ)^2) ≤ decayQ σ m :=
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (Real.exp_pos _).le) hc
  have hE (a b : ℝ) : 1 / ((1/4)*Real.exp (-a-b)) = 4*(Real.exp a*Real.exp b) := by
    rw [show -a-b = -(a+b) by ring,Real.exp_neg,Real.exp_add]
    field_simp
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg (gridN m:ℝ)))
    (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*((gridN m:ℝ)+2)))
  rw [← add_mul] at h1
  have h2 := mul_le_mul (rConstant_ok σ) h1 (by positivity) (by unfold rConstant;positivity)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ 20*((m:ℝ)+((σ:ℝ)+1)+1)*(1+(m:ℝ)+2*((σ:ℝ)+1)))
  unfold costTest radius E floorP
  rw [div_eq_mul_one_div _ ((1/4)*Real.exp _),hE]
  unfold rBudget
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat]
  unfold gridN at *
  convert h3 using 1 <;> ring

theorem limitQ_ok (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) (m : ℕ) :
    p.cutoffTest m ≤ (limitQ k σ m:ℝ) := by
  have hp : 0 < σ := by exact_mod_cast (show 0 < (σ:ℝ) by rw [hs];exact p.hs)
  simp only [limitQ,cutoffTest,Rat.cast_max,Rat.cast_mul,Rat.cast_ofNat]
  refine max_le_max ?_ (max_le_max (hBudget_ok p hk hs m)
    (max_le_max (omitted_ok σ m) (max_le_max (source_test p hk hs m) ?_)))
  · rw [← hs];exact rBudget_ok hp m
  rw [← hs];exact noise_test hp m
end Wits.Gaussian.Quad
