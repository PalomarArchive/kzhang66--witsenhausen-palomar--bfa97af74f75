/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CutoffRate

@[expose] public section
/- The first three tests of C.1. Their normalized left sides are
   bounded by decaying exponentials in m squared. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Cutoff
open Parameters
set_option maxHeartbeats 1400000
def costTest (σ : ℝ) (m : ℕ) :=
  20*((m:ℝ)+(σ+1)+1)*radius σ m (gridN m)

theorem slow_grid : Slow (fun m => (gridN m:ℝ)) := by
  simpa only [gridN,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
    (Slow.constant 100).mul Slow.linear.sq

theorem pow_decay (n : ℕ) :
    (1/2:ℝ)^n = Real.exp (-(n:ℝ)*Real.log 2) := by
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div_pow,one_div]

theorem slow_sum_factor (σ : ℝ) :
    Slow (fun m : ℕ => 20*((m:ℝ)+(σ+1)+1)*(1+(m:ℝ)+2*(σ+1))*(2*scale σ)*
      (4*Real.exp (4*(σ+1)^2))) := by
  have h1 := (Slow.constant 20).mul ((Slow.linear.add (Slow.constant (σ+1))).add (Slow.constant 1))
  have h2 := ((Slow.constant 1).add Slow.linear).add (Slow.constant (2*(σ+1)))
  exact ((h1.mul h2).mul (Slow.constant _)).mul (Slow.constant _)

theorem receiver_decay (σ : ℝ) : Decay (costTest σ) := by
  let A (m : ℕ) := 20*((m:ℝ)+(σ+1)+1)*(1+(m:ℝ)+2*(σ+1))*(2*scale σ)*
    (4*Real.exp (4*(σ+1)^2))
  let L := Real.log 2
  have h1 : 0 < 95*L-1 := by unfold L;linarith [Real.log_two_gt_d9]
  have h2 : 0 < 100*L-1 := by unfold L;linarith [Real.log_two_gt_d9]
  have hh : costTest σ =
      fun m : ℕ =>
        A m * (gridN m:ℝ)^2 * Real.exp (-(95*L-1)*(m:ℝ)^2) +
        A m * (2*((gridN m:ℝ)+2)) * Real.exp (-(100*L-1)*(m:ℝ)^2) := by
    funext m
    have hx : (2:ℝ)^(5*m^2) = Real.exp (((5*m^2:ℕ):ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    have hE (a b : ℝ) : 1 / ((1/4)*Real.exp (-a-b)) = 4*(Real.exp a*Real.exp b) := by
      rw [show -a-b = -(a+b) by ring,Real.exp_neg,Real.exp_add]
      field_simp
    unfold costTest radius E floorP
    rw [pow_decay,hx,div_eq_mul_one_div _ ((1/4)*Real.exp _),hE]
    unfold gridN A L
    simp only [gridN,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [show -(95*Real.log 2-1)*(m:ℝ)^2 =
      (5*(m:ℝ)^2)*Real.log 2 + -(100*(m:ℝ)^2)*Real.log 2 + (m:ℝ)^2 by ring,
      show -(100*Real.log 2-1)*(m:ℝ)^2 =
        -(100*(m:ℝ)^2)*Real.log 2 + (m:ℝ)^2 by ring]
    simp only [Real.exp_add]
    ring
  rw [hh]
  have hs : Slow A := slow_sum_factor σ
  exact Decay.add (slow_decay h1 (hs.mul slow_grid.sq) (.of_forall fun _ => le_rfl))
    (slow_decay h2 (hs.mul ((Slow.constant 2).mul
      (slow_grid.add (Slow.constant 2)))) (.of_forall fun _ => le_rfl))

theorem omitted_decay : Decay (fun m : ℕ =>
    (1/2:ℝ)^(gridN m)+(2:ℝ)^(-(m:ℝ)^2/64)) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Decay.add
  · refine ⟨100*Real.log 2,by positivity,.of_forall fun m => ?_⟩
    dsimp only
    rw [pow_decay,gridN]
    push_cast
    apply le_of_eq
    congr 1
    ring
  refine ⟨Real.log 2/64,by positivity,.of_forall fun m => ?_⟩
  dsimp only
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply le_of_eq
  congr 1
  ring

theorem H_polynomial (K m s : ℝ) :
    let c := 3*m+2*s+2
    H K m s = 1+2*K*m + ((4*(∫ z, |z|^3 ∂noise)+4*c*(∫ z, |z|^2 ∂noise))+
      ((4+c^2)*(∫ z, |z|^1 ∂noise)+2*c)) := by
  intro c
  have hi (i : ℕ) : Integrable (fun z : ℝ => |z|^i) noise := by
    simpa only [abs_pow] using (Transfer.noise_int i).abs
  have he : M m s = fun z : ℝ => (4*|z|^3+4*c*|z|^2)+((4+c^2)*|z|^1+2*c) := by
    funext z
    unfold M W c;ring
  have h1 := (hi 3).const_mul 4
  have h2 := (hi 2).const_mul (4*c)
  have h3 := (hi 1).const_mul (4+c^2)
  have h4 : Integrable (fun _ => 2*c) noise := integrable_const _
  have hi1 : Integrable (fun z : ℝ => 4*|z|^3+4*c*|z|^2) noise := h1.add h2
  have hi2 : Integrable (fun z : ℝ => (4+c^2)*|z|^1+2*c) noise := h3.add h4
  rw [H,he,integral_add hi1 hi2,integral_add h1 h2,integral_add h3 h4]
  simp only [integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem slow_H (K s : ℝ) : Slow (fun m : ℕ => H K m s) := by
  simp only [H_polynomial]
  have hc := (((Slow.constant 3).mul Slow.linear).add (Slow.constant (2*s))).add (Slow.constant 2)
  exact ((Slow.constant 1).add ((Slow.constant (2*K)).mul Slow.linear)).add
    (((Slow.constant _).add (((Slow.constant 4).mul hc).mul (Slow.constant _))).add
      ((((Slow.constant 4).add hc.sq).mul (Slow.constant _)).add ((Slow.constant 2).mul hc)))

theorem rounding_decay (p : Parameters) :
    Decay (fun m : ℕ => p.modulus m*m*(1/2:ℝ)^(gridN m)) := by
  apply slow_decay (show 0 < 100*Real.log 2 by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2);positivity)
    ((slow_H (p.k^2) (p.σ+1)).mul Slow.linear)
  refine .of_forall fun m => ?_
  rw [pow_decay,gridN,modulus]
  push_cast
  rw [show -(100*(m:ℝ)^2)*Real.log 2 = -(100*Real.log 2)*(m:ℝ)^2 by ring]
end Wits.Gaussian.Cutoff
