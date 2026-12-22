/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Density

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline
variable {a b : ℝ} {A ρ : ℝ → ℝ}

/-- The perturbation is placed inside the fifth root, as in line 586. -/
def smoothRoot (A : ℝ → ℝ) (ε t : ℝ) := (A t + ε^5)^(1/5:ℝ)
def rootMass (a b : ℝ) (A : ℝ → ℝ) (ε : ℝ) := ∫ t in Icc a b, smoothRoot A ε t
def smoothDensity (a b : ℝ) (A : ℝ → ℝ) (ε t : ℝ) :=
  smoothRoot A ε t / rootMass a b A ε

theorem root_bounds {ε t : ℝ} (ha : 0 ≤ A t) (he : 0 < ε) :
    ε ≤ smoothRoot A ε t ∧ smoothRoot A ε t ≤ fifth A t + ε := by
  have hx : 0 < smoothRoot A ε t := by unfold smoothRoot; positivity
  have ht : 0 ≤ fifth A t := Real.rpow_nonneg ha _
  have h5 : smoothRoot A ε t ^5 = A t+ε^5 :=
    fifth_root_of_profile (by positivity)
  have h0 : fifth A t ^5 = A t := fifth_root_of_profile ha
  constructor
  · rw [← pow_le_pow_iff_left₀ he.le hx.le (by decide : (5:ℕ) ≠ 0),h5]
    linarith
  rw [← pow_le_pow_iff_left₀ hx.le (by positivity) (by decide : (5:ℕ) ≠ 0),h5,← h0]
  linarith only [show 0 ≤ 5*(fifth A t)^4*ε + 10*(fifth A t)^3*ε^2 +
    10*(fifth A t)^2*ε^3 + 5*fifth A t*ε^4 by positivity]

theorem smooth_properties (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ t ∈ Icc a b, 0 ≤ A t) {ε : ℝ} (he : 0 < ε) :
    ContinuousOn (smoothRoot A ε) (Icc a b) ∧
    0 < rootMass a b A ε ∧ rootMass a b A ε ≤ (∫ t in Icc a b, fifth A t) + (b-a)*ε ∧
    ContinuousOn (smoothDensity a b A ε) (Icc a b) ∧
    (∀ t ∈ Icc a b, 0 < smoothDensity a b A ε t) ∧
    (∫ t in Icc a b, smoothDensity a b A ε t) = 1 := by
  have hs : ContinuousOn (smoothRoot A ε) (Icc a b) :=
    (hA.add continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num))
  have hf : ContinuousOn (fifth A) (Icc a b) :=
    hA.rpow_const (fun _ _ => Or.inr (by norm_num))
  have hm : 0 < rootMass a b A ε := by
    have h : (∫ _ in Icc a b, ε) ≤ rootMass a b A ε := by
      apply integral_mono_ae (continuousOn_const.integrableOn_Icc) hs.integrableOn_Icc
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (root_bounds (ha t ht) he).1
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hab.le] at h
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) he) h
  refine ⟨hs,hm,?_,hs.div_const _,?_,?_⟩
  · have h : rootMass a b A ε ≤ (∫ t in Icc a b, fifth A t + ε) := by
      apply integral_mono_ae hs.integrableOn_Icc
        (hf.integrableOn_Icc.add continuousOn_const.integrableOn_Icc)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (root_bounds (ha t ht) he).2
    rw [integral_add hf.integrableOn_Icc continuousOn_const.integrableOn_Icc,setIntegral_const,
      smul_eq_mul,Real.volume_real_Icc_of_le hab.le] at h
    exact h
  · exact fun t ht => div_pos (he.trans_le (root_bounds (ha t ht) he).1) hm
  · unfold smoothDensity
    rw [integral_div]
    exact div_self hm.ne'

end Wits.Gaussian.V14
