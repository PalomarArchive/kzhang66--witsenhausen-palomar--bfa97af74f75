/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalCutoffs

@[expose] public section
/- The common relaxed rational test still has the linear bound for m². -/
open Filter Topology
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 1300000

theorem exp_large (σ : ℚ) (m : ℕ) :
    (m:ℝ)^2/(denomQ σ:ℝ) ≤ (exponentQ σ m:ℝ)+1 := by
  have h : (m:ℚ)^2/denomQ σ ≤ (exponentQ σ m:ℚ)+1 := (Nat.lt_floor_add_one _).le
  rw [← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  exact h

theorem mult_decay (σ : ℚ) {f : ℕ → ℝ} (hf : Slow f) (h : ∀ i, 0 ≤ f i) :
    Decay (fun m => f m*(decayQ σ m:ℝ)) := by
  have hd : (0:ℝ) < (denomQ σ:ℝ) := by unfold denomQ;push_cast;positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine slow_decay (div_pos hl hd) (hf.mul (Slow.constant 2)) (.of_forall fun i => ?_)
  rw [decayQ_cast,pow_decay,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h i)
  conv_rhs => lhs;rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_right (exp_large σ i) hl.le
  rw [show -(Real.log 2/(denomQ σ:ℝ))*(i:ℝ)^2 =
    -((i:ℝ)^2/(denomQ σ:ℝ)*Real.log 2) by ring]
  linarith only [this]

theorem rSlow (σ : ℚ) : Slow (fun m => (rBudget σ m:ℝ)) := by
  have h1 := (Slow.constant 20).mul ((Slow.linear.add (Slow.constant ((σ:ℝ)+1))).add (Slow.constant 1))
  have h2 := ((Slow.constant 1).add Slow.linear).add (Slow.constant (2*((σ:ℝ)+1)))
  have h3 := slow_grid.sq.add ((Slow.constant 2).mul (slow_grid.add (Slow.constant 2)))
  simpa only [rBudget,gridN,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,
    Rat.cast_ofNat,Rat.cast_one] using (((h1.mul h2).mul (Slow.constant (rConstant σ:ℝ))).mul h3)

theorem hSlow (k σ : ℚ) : Slow (fun m => (hBudget k σ m:ℝ)) := by
  have h1 := ((Slow.constant 3).mul Slow.linear).add (Slow.constant (2*((σ:ℝ)+1)))
  have hc := h1.add (Slow.constant 2)
  have h2 := (Slow.constant (4*4)).add ((Slow.constant 4).mul hc)
  have h3 := (((Slow.constant 4).add hc.sq).mul (Slow.constant 2)).add ((Slow.constant 2).mul hc)
  have h4 := (Slow.constant 1).add ((Slow.constant (2*(k:ℝ)^2)).mul Slow.linear)
  simpa only [hBudget,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,
    Rat.cast_ofNat,Rat.cast_one] using ((h4.add (h2.add h3)).mul Slow.linear)

theorem test_decay (k : ℚ) {σ : ℚ} (hs : 0 < σ) : Decay (fun m => (limitQ k σ m:ℝ)) := by
  have hr := mult_decay σ (rSlow σ) (fun i => by unfold rBudget rConstant;positivity)
  have hh := mult_decay σ (hSlow k σ) (fun i => by unfold hBudget;positivity)
  have h1 := mult_decay σ (Slow.constant 2) (fun i => by norm_num)
  have h2 := mult_decay σ (Slow.constant (srcQ k σ:ℝ)) (fun i => by unfold srcQ;positivity)
  have h3 := mult_decay σ (Slow.constant (noiseQ σ:ℝ)) (fun i => by unfold noiseQ;positivity)
  simpa only [limitQ,Rat.cast_max,Rat.cast_mul,Rat.cast_ofNat] using
    hr.max (hh.max (h1.max (h2.max h3)))
end Wits.Gaussian.Quad
