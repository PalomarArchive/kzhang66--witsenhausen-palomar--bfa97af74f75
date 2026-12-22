/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14SmoothKnots

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline
variable {a b : ℝ} {A ρ : ℝ → ℝ}

theorem smooth_squeeze (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ t ∈ Icc a b, 0 ≤ A t) {ε : ℝ} (he : 0 < ε) :
    (∫ t in Icc a b, fifth A t)^5 ≤ (∫ t in Icc a b, A t / smoothDensity a b A ε t ^4) ∧
    (∫ t in Icc a b, A t / smoothDensity a b A ε t ^4) ≤
      ((∫ t in Icc a b, fifth A t)+(b-a)*ε)^5 := by
  obtain ⟨hs,hm,hu,hd,hp,hi⟩ := smooth_properties hab hA ha he
  refine ⟨(profile_ineq hab hA ha hd hp hi).1,?_⟩
  let m := rootMass a b A ε
  have h1 : (∫ t in Icc a b, A t / smoothDensity a b A ε t ^4) ≤
      ∫ t in Icc a b, smoothRoot A ε t * m^4 := by
    have hq : ContinuousOn (fun t => A t / smoothDensity a b A ε t ^4) (Icc a b) :=
      hA.div (hd.pow 4) (fun t ht => (pow_pos (hp t ht) _).ne')
    apply integral_mono_ae hq.integrableOn_Icc (hs.integrableOn_Icc.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [div_le_iff₀ (pow_pos (hp t ht) 4)]
    have heq : smoothRoot A ε t ^5 = A t + ε^5 :=
      fifth_root_of_profile (add_nonneg (ha t ht) (pow_nonneg he.le _))
    apply (le_add_of_nonneg_right (show 0 ≤ ε^5 by positivity) : A t ≤ _).trans_eq
    rw [← heq]
    unfold smoothDensity m
    field_simp
  rw [integral_mul_const,show (∫ t in Icc a b, smoothRoot A ε t) = m from rfl,
    show m*m^4 = m^5 by ring] at h1
  exact h1.trans (pow_le_pow_left₀ hm.le hu 5)

theorem smooth_limit (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ t ∈ Icc a b, 0 ≤ A t) :
    Tendsto (fun ε => ∫ t in Icc a b, A t / smoothDensity a b A ε t ^4)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in Icc a b, fifth A t)^5)) := by
  let f := fun ε : ℝ => ((∫ t in Icc a b, fifth A t)+(b-a)*ε)^5
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 ((∫ t in Icc a b, fifth A t)^5)) := by
    simpa [f] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (smooth_squeeze hab hA ha (show 0 < ε from he)).1
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (smooth_squeeze hab hA ha (show 0 < ε from he)).2

end Wits.Gaussian.V14
