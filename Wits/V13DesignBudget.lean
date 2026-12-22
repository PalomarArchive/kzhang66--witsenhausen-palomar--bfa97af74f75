/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignBox
public import Wits.FineWeight

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

open Central Refit
def lineBill (p : Parameters) (A : ℝ → ℝ) (u v x : ℝ) :=
  dens p x*Knots.bill p A x (u+v*x)
def boxBound (p : Parameters) (r q : ℝ) :=
  dens p 0/(p.k^2*dens p r)*(p.k^2*r^2+(2+q)^2)

theorem continuous_bill (H : Response p A B) (u v : ℝ) :
    Continuous (lineBill p A u v) := by
  have hr := H.smooth
  have hf := Fine.d_cont p
  unfold lineBill Knots.bill row
  fun_prop

theorem line_budget (H : Response p A B) (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hab : a < b) (hr : Icc a b ⊆ Icc (-r) r)
    (hc : (∫ x in a..b, lineBill p A u v x) ≤ ∫ x in a..b, lineBill p A 0 0 x) :
    (∫ x in a..b, (u+(v-1)*x)^2)/(b-a) ≤ boxBound p r q := by
  have hn := (Real.sqrt_nonneg _).trans hm
  have hf := Fine.d_pos p r
  have h0 := Fine.d_pos p 0
  have hk := p.hk
  let t := p.k^2*dens p r
  let L := p.k^2*r^2+(2+q)^2
  have ht : 0 < t := by unfold t;positivity
  have he : t*(∫ x in a..b, (u+(v-1)*x)^2) ≤ (∫ x in a..b, lineBill p A u v x) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab.le (by apply Continuous.intervalIntegrable;fun_prop)
      ((continuous_bill H _ _).intervalIntegrable _ _)
    intro x hx
    have hd : dens p r ≤ dens p x := Stage.dens_down p ((abs_le.mpr (hr hx)).trans (le_abs_self r))
    unfold t lineBill Knots.bill row
    rw [show u+(v-1)*x = u+v*x-x by ring, mul_comm (p.k^2) (dens p r),mul_assoc]
    exact mul_le_mul hd (le_add_of_nonneg_right (R_nn _ _)) (by positivity) (Stage.dens_nn p x)
  have he' : (∫ x in a..b, lineBill p A 0 0 x) ≤ (b-a)*(dens p 0 * L) := by
    rw [←smul_eq_mul,←intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hab.le
      ((continuous_bill H _ _).intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    have hd : dens p x ≤ dens p 0 := Stage.dens_down p (by rw [abs_zero];positivity)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hr hx)) 2
    rw [sq_abs] at h1
    simp only [lineBill,Knots.bill,row,zero_mul,zero_add,zero_sub,neg_sq]
    exact mul_le_mul hd (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (R_zero hn (Inverse.input_bounds H hm).2.2.1)) (add_nonneg (by positivity) (R_nn _ _)) h0.le
  have ht' := he.trans (hc.trans he')
  rw [div_le_iff₀ (sub_pos.mpr hab)]
  apply le_of_mul_le_mul_left _ ht
  apply ht'.trans_eq
  change _ = t*(dens p 0/t*L*(b-a))
  field_simp
end Design

end Wits.Gaussian.V13
