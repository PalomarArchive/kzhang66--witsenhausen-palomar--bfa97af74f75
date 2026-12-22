/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxActual

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
variable {p : Parameters}

theorem charge_le (hk : p.k ≤ 0.2002) (d : ℤ) (u : Steps) (hu : ordered u)
    (i : ℤ) (z : ℝ) :
    (multiplier:ℝ)*charge p d u i z ≤ quad ((unit:ℝ)*p.σ) (riskBill d u) i z := by
  have hA : (multiplier:ℝ)*p.k^2 ≤ (A:ℝ)*unit^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.hk.le hk 2) multiplier_pos.le)
    apply le_of_eq
    unfold A multiplier B
    push_cast
    ring
  have hs : (unit:ℝ)^2*(val i-p.σ*z)^2 = ((i:ℝ)-((unit:ℝ)*p.σ)*z)^2 := by
    rw [←mul_pow,mul_sub,val_scale,←mul_assoc]
  rw [charge,row,mul_add,quad,←hs,←mul_assoc,←mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  have h := mul_le_mul_of_nonneg_left (risk_est d u hu i) (show 0 ≤ (B:ℝ) by unfold B;norm_num)
  unfold multiplier
  push_cast
  linarith only [h]

theorem quad_convex {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (l h : ℝ) (r : ℤ → ℤ) (i : ℤ) (z : ℝ) :
    quad ((1-w)*l+w*h) r i z ≤ (1-w)*quad l r i z+w*quad h r i z := by
  have ha : 0 ≤ (A:ℝ) := by unfold A; rw [Int.cast_mul];exact mul_nonneg (by norm_num) prec_real.le
  unfold quad
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha hw) (sub_nonneg.mpr hw'))
    (sq_nonneg ((l-h)*z))]

def ratio (p : Parameters) := ((unit:ℝ)*p.σ-499800)/400
theorem ratio_ok (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    0 ≤ ratio p ∧ ratio p ≤ 1 := by
  unfold ratio unit
  norm_num
  constructor <;> linarith

theorem blend (hk : p.k ≤ 0.2002) (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (d : ℤ) (u : Steps) (hu : ordered u) (i : ℤ) (z : ℝ) :
    (multiplier:ℝ)*charge p d u i z ≤ (1-ratio p)*quad 499800 (riskBill d u) i z+
      ratio p*quad 500200 (riskBill d u) i z := by
  have ⟨h1,h2⟩ := ratio_ok hs hs'
  have he : (unit:ℝ)*p.σ = (1-ratio p)*499800+ratio p*500200 := by unfold ratio;ring
  apply (charge_le hk d u hu i z).trans
  rw [he]
  exact quad_convex h1 h2 _ _ _ _ _

end Wits.Gaussian.TableBound
