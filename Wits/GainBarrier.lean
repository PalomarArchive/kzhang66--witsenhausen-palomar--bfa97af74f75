/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralMean

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Dual
variable {a b K : ℝ} {f : ℝ → ℝ}

/- A continuous weight vanishing at the two endpoints and outside
   the interval. It works simultaneously at every state. -/
theorem chord_weight (hab : a < b) (hc : Continuous f) (K : ℝ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ z, 0 ≤ w z) ∧
      (∀ x v u, Opt K f x u → w v ≤ row K f x v-row K f x u) ∧
      (∫ t in a..b, f t) - (b-a)*((f a+f b)/2+K*(b-a)^2/6) ≤ ∫ t in a..b, w t := by
  let B := (H K f b-H K f a)/(b-a)
  let A := H K f a-B*a
  have h1 : H K f a = A+B*a := by unfold A;ring
  have h2 : H K f b = A+B*b := by
    have hB : B*(b-a) = H K f b-H K f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    unfold A;linarith
  let E := fun v => H K f v-(A+B*v)
  let w := fun v => max 0 (E (max a (min v b)))
  have he : Continuous E := by unfold E H;fun_prop
  have hw : Continuous w := by unfold w;fun_prop
  have h0 (v) (hv : v ∈ Icc a b) : w v = max 0 (E v) := by
    unfold w; rw [min_eq_left hv.2,max_eq_right hv.1]
  refine ⟨w,hw,fun _ => le_max_left _ _,?_,?_⟩
  · intro x v u hu
    have hn := sub_nonneg.mpr (hu v)
    rcases le_total v a with h|h
    · simpa only [w,min_eq_left (h.trans hab.le),max_eq_left h,E,h1,sub_self,max_self] using hn
    rcases le_total b v with h'|h'
    · simpa only [w,min_eq_right h',max_eq_right hab.le,E,h2,sub_self,max_self] using hn
    rw [h0 v ⟨h,h'⟩]
    refine max_le hn ?_
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    unfold E H row
    unfold H at h1 h2
    have hu1 := mul_le_mul_of_nonneg_left (hu a) (sub_nonneg.mpr h')
    have hu2 := mul_le_mul_of_nonneg_left (hu b) (sub_nonneg.mpr h)
    unfold row at hu1 hu2
    linear_combination hu1 + hu2 + (b-v)*h1 + (v-a)*h2
  have hm : (∫ v in a..b, E v) ≤ ∫ v in a..b, w v :=
    intervalIntegral.integral_mono_on hab.le (he.intervalIntegrable _ _) (hw.intervalIntegrable _ _)
      fun v hv => by rw [h0 v hv]; exact le_max_right _ _
  let G := fun v => K*v^3/3+(∫ u in a..v, f u) - (A*v+B*v^2/2)
  have hg (v) : HasDerivAt G (E v) v := by
    unfold G E H
    convert (((((hasDerivAt_id' v).pow 3).const_mul K).div_const 3).add
      (primitive hc a v)).sub
      (((hasDerivAt_id' v).const_mul A).add ((((hasDerivAt_id' v).pow 2).const_mul B).div_const 2)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hg v)
    (he.intervalIntegrable _ _)] at hm
  simp only [G,intervalIntegral.integral_same,add_zero] at hm
  unfold H at h1 h2
  linear_combination hm - (b-a)/2*h1 - (b-a)/2*h2

end Wits.Gaussian.Gain
