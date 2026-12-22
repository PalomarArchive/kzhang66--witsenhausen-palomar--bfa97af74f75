/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSecant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

theorem tilt (h : ∀ x, AnalyticAt ℝ F x) (hab : a < b)
    (hh : ∀ v ∈ Icc a b, -q ≤ deriv (deriv F) v) (hv : v ∈ Icc a b) :
    F v - secant a b (F a) (F b) v ≤ q/2*(v-a)*(b-v) := by
  let P := fun x => F x + q/2*x^2
  have hp (x : ℝ) : HasDerivAt P (deriv F x + q*x) x := by
    convert (h x).differentiableAt.hasDerivAt.add
      (((hasDerivAt_id' x).pow 2).const_mul (q/2)) using 1
    norm_num
    ring
  have hd : deriv P = fun x => deriv F x + q*x := funext fun x => (hp x).deriv
  have hq (x : ℝ) : HasDerivAt (deriv P) (deriv (deriv F) x + q) x := by
    rw [hd]
    simpa only [mul_one] using (h x).deriv.differentiableAt.hasDerivAt.fun_add ((hasDerivAt_id' x).const_mul q)
  have hc : ConvexOn ℝ (Icc a b) P := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun x _ => (hp x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hq x).differentiableAt.differentiableWithinAt)
    intro x hx
    change 0 ≤ deriv (deriv P) x
    rw [(hq x).deriv]
    linarith [hh x hx]
  have hu := sub_pos.mpr hab
  have he := hc.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr hv.2) hu.le)
    (div_nonneg (sub_nonneg.mpr hv.1) hu.le)
    (by rw [← add_div,show b-v+(v-a) = b-a by ring,div_self hu.ne'])
  simp only [smul_eq_mul] at he
  rw [show (b-v)/(b-a)*a+(v-a)/(b-a)*b = v by field_simp;ring] at he
  rw [sub_le_iff_le_add]
  unfold P at he
  apply (le_sub_iff_add_le.mpr he).trans_eq
  unfold secant
  field_simp
  ring
end Inverse

end Wits.Gaussian.V13
