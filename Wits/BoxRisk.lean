/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxStep

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
def probCharge (v x : ℤ) := v*(if 0 ≤ v then upperQ x else lowerQ x)
def riskJump (u v c w : ℤ) := probCharge ((u-w)^2-(u-v)^2) (c-u)
def riskBill (a : ℤ) (s : Steps) (u : ℤ) := P*(u-a)^2 + total (riskJump u) a s

theorem prob_est (v x : ℤ) : (v:ℝ)*((P:ℝ)*Q (val x)) ≤ (probCharge v x:ℝ) := by
  unfold probCharge
  rw [Int.cast_mul]
  split
  · exact mul_le_mul_of_nonneg_left (Q_box x).2 (by exact_mod_cast (by assumption : 0 ≤ v))
  exact mul_le_mul_of_nonpos_left (Q_box x).1 (Int.cast_nonpos.mpr (le_of_not_ge (by assumption)))

theorem total_le {f : ℤ → ℤ → ℤ → ℝ} {g : ℤ → ℤ → ℤ → ℤ} {C : ℝ}
    (he : ∀ i c j, C*f i c j ≤ (g i c j:ℝ)) (a : ℤ) (s : Steps) :
    C*total f a s ≤ ((total g a s:ℤ):ℝ) := by
  induction s generalizing a with
  | nil => simp [total]
  | cons w t ih =>
    obtain ⟨c,b⟩ := w
    rw [total,total,Int.cast_add,mul_add]
    exact add_le_add (he _ _ _) (ih _)

theorem val_scale (a : ℤ) : (unit:ℝ)*val a = a := mul_div_cancel₀ _ unit_real.ne'
theorem val_scale_sq (a b : ℤ) : (unit:ℝ)^2*(val a-val b)^2 = ((a:ℝ)-b)^2 := by
  rw [← mul_pow,mul_sub,val_scale,val_scale]

theorem risk_step (u v c w : ℤ) :
    ((P:ℝ)*(unit:ℝ)^2)*(∫ _z : ℝ in Set.Ici (val c-val u),
      (val u-val w)^2-(val u-val v)^2 ∂noise) ≤ (riskJump u v c w:ℝ) := by
  rw [setIntegral_const,smul_eq_mul,← val_sub c u]
  have he := prob_est ((u-w)^2-(u-v)^2) (c-u)
  simp only [Int.cast_sub,Int.cast_pow,Q] at he
  rw [mul_assoc,mul_left_comm ((unit:ℝ)^2),mul_sub ((unit:ℝ)^2),val_scale_sq,val_scale_sq]
  unfold riskJump
  linarith only [he]

theorem risk_est (a : ℤ) (s : Steps) (ho : ordered s) (u : ℤ) :
    (P:ℝ)*(unit:ℝ)^2 * R (table a s) (val u) ≤ (riskBill a s u:ℝ) := by
  let f := fun v : ℤ => fun _z : ℝ => (val u-val v)^2
  have he := (expect_table f (fun _ => integrable_const _) (val u) a s ho).2
  change (P:ℝ)*(unit:ℝ)^2*(∫ z, f (pick a s (val u+z)) z ∂noise) ≤ _
  rw [he,riskBill,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,mul_add]
  apply add_le_add
  · unfold f
    rw [integral_const,probReal_univ,one_smul,mul_assoc,val_scale_sq]
  exact total_le (fun _ _ _ => risk_step u _ _ _) a s

end Wits.Gaussian.TableBound
