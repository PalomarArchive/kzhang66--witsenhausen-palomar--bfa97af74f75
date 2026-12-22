/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FifthRoot

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline
variable {a b : ℝ} {A ρ : ℝ → ℝ}

theorem young_eq {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hc : 0 ≤ C) :
    u^5/v^4 = 5*C^4*u - 4*C^5*v ↔ u = C*v := by
  rw [div_eq_iff (pow_pos hv 4).ne']
  constructor
  · intro h
    have hq : (u-C*v)^2 * (u^3+2*u^2*(C*v)+3*u*(C*v)^2+4*(C*v)^3) = 0 := by
      linarith only [h]
    by_contra hn
    have hpos : 0 < u^3+2*u^2*(C*v)+3*u*(C*v)^2+4*(C*v)^3 := by
      rcases hu.eq_or_lt with hu0|hu0
      · have hcp : 0 < C := lt_of_le_of_ne hc (by
          intro hz
          exact hn (by rw [← hu0,← hz,zero_mul]))
        positivity
      · positivity
    exact (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hpos).ne' hq
  · intro he
    rw [he]
    ring

theorem fifth_equality (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ t ∈ Icc a b, 0 ≤ A t) (hr : ContinuousOn ρ (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < ρ t) (hi : (∫ t in Icc a b, ρ t) = 1) :
    (∫ t in Icc a b, A t^5 / ρ t^4) = (∫ t in Icc a b, A t)^5 ↔
      ∀ t ∈ Icc a b, A t = (∫ u in Icc a b, A u)*ρ t := by
  let C := ∫ t in Icc a b, A t
  have hc : 0 ≤ C := setIntegral_nonneg measurableSet_Icc ha
  let U := fun t => A t^5 / ρ t^4
  let V := fun t => 5*C^4*A t - 4*C^5*ρ t
  have hU : ContinuousOn U (Icc a b) :=
    (hA.pow 5).div (hr.pow 4) (fun t ht => (pow_pos (hp t ht) 4).ne')
  have hV : ContinuousOn V (Icc a b) :=
    (continuousOn_const.mul hA).sub (continuousOn_const.mul hr)
  have hval : (∫ t in Icc a b, V t) = C^5 := by
    unfold V
    rw [integral_sub ((hA.integrableOn_Icc).const_mul _) ((hr.integrableOn_Icc).const_mul _),
      integral_const_mul,integral_const_mul,hi]
    unfold C
    ring
  change (∫ t in Icc a b, U t) = C^5 ↔ ∀ t ∈ Icc a b, A t = C*ρ t
  rw [← hval]
  constructor
  · intro he
    have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] (U - V) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact sub_nonneg.mpr (fifth_young (ha t ht) (hp t ht) hc)
    have hz : (∫ t in Icc a b, (U - V) t) = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub hU.integrableOn_Icc hV.integrableOn_Icc,he,sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn
      (hU.integrableOn_Icc.sub hV.integrableOn_Icc)).mp hz
    have hcl : Icc a b ⊆ closure (interior (Icc a b)) := by
      rw [interior_Icc,closure_Ioo hab.ne]
    have hev := Measure.eqOn_of_ae_eq hae (hU.sub hV) continuousOn_const hcl
    intro t ht
    apply (young_eq (ha t ht) (hp t ht) hc).mp
    exact sub_eq_zero.mp (show U t - V t = 0 from hev ht)
  · intro h
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht =>
      (young_eq (ha t ht) (hp t ht) hc).mpr (h t ht))

end Wits.Gaussian.V14
