/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Field

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V11.Field
open Parameters Transfer Stability
open Observe (budget budget_pos prior prior_budget decay decay_nn shell_density zone_mass bill err)
set_option maxHeartbeats 2300000
variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem joint_est (ht : Control p h T) {m u v : ℝ} (hm : 2*(radius p) ≤ m)
    (hu : |u| ≤ m) (hv : |v| ≤ m) (z : ℝ) :
    err (h) u v z ≤ (1+128*m^4+8*z^4)*(u-v)^2 := by
  have hm' : 0 ≤ m := (abs_nonneg _).trans hu
  have h1 : |h (u+z)-h (v+z)| ≤ (2*m+|z|)^2*|u-v| := by
    have e := ht.lip
      (by linarith [abs_add_le u z] : |u+z| ≤ m+|z|)
      (by linarith [abs_add_le v z] : |v+z| ≤ m+|z|)
    rw [add_sub_add_right_eq_sub] at e
    apply e.trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by have := (radpos p);positivity) (by linarith) 2) (abs_nonneg _)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow,sq_abs,←pow_mul] at h2
  have h3 : (2*m+|z|)^2 ≤ 8*m^2 + 2*z^2 := by
    linarith [sq_nonneg (2*m-|z|),sq_abs z]
  have h4 : (2*m+|z|)^4 ≤ 128*m^4+8*z^4 := by
    linarith [pow_le_pow_left₀ (sq_nonneg _) h3 2,sq_nonneg (8*m^2-2*z^2)]
  unfold err
  norm_num at h2
  linarith only [h2,mul_le_mul_of_nonneg_right h4 (sq_nonneg (u-v))]

theorem bill_est (ht : Control p h T) {m u v : ℝ} (hm : 2*(radius p) ≤ m)
    (hu : |u| ≤ m) (hv : |v| ≤ m) :
    bill (h) u v ≤ (25+128*m^4)*(u-v)^2 := by
  have hi : Integrable (fun z => 1+128*m^4+8*z^4) noise :=
    (integrable_const _).add ((Transfer.noise_int 4).const_mul 8)
  apply le_trans (integral_mono_of_nonneg (μ := noise)
    (f := err (h) u v) (.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (hi.mul_const ((u-v)^2)) (.of_forall (joint_est ht hm hu hv)))
  rw [integral_mul_const,integral_add (integrable_const _) ((Transfer.noise_int 4).const_mul 8),
    integral_const,probReal_univ,one_smul,integral_const_mul,noise_four]
  exact le_of_eq (by ring)

def localC (p : Parameters) := (25+128*(H p)^4)*(2*H p)
theorem localC_pos (p : Parameters) : 0 < localC p := by
  have hp : 0 < H p := by linarith [H_min p]
  unfold localC;positivity

theorem near_bill (ht : Control p h T) {q x u : ℝ}
    (hx : 1+|x| ≤ q) (hu : |u| ≤ H p*(1+|x|)) :
    bill (h) u (T x) ≤ localC p*q^5*|u-T x| := by
  have hp : 0 < H p := by linarith [H_min p]
  have hq : 1 ≤ q := by linarith [abs_nonneg x]
  have h0 := mul_le_mul_of_nonneg_left hx hp.le
  have hv : |T x| ≤ H p*q := by
    have hi := ht.sig x
    unfold H at *
    linarith [abs_nonneg x,(radpos p),mul_nonneg (radpos p).le (abs_nonneg x)]
  have hm : 2*(radius p) ≤ H p*q := by
    apply le_trans _ (le_mul_of_one_le_right hp.le hq)
    unfold H;linarith [(radpos p)]
  apply (bill_est ht hm (hu.trans h0) hv).trans
  have hu' : (u-T x)^2 ≤ 2*H p*q*|u-T x| := by
    rw [←sq_abs,sq]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [abs_sub u (T x)]
  have h3 : 25+128*(H p*q)^4 ≤ (25+128*(H p)^4)*q^4 := by
    linarith [one_le_pow₀ hq (n := 4)]
  apply le_trans (mul_le_mul h3 hu' (sq_nonneg _) (by positivity))
  unfold localC;exact le_of_eq (by ring)

end Wits.Gaussian.V11.Field
