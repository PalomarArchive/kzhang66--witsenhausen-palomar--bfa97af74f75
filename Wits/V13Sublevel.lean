/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13E2

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def testLevel (S : ℝ → ℝ) (v x : ℝ) := if S x ≤ v then (1:ℝ) else 0

theorem level_id (hs : Measurable U) (p : Parameters) (v : ℝ) :
    Integrable (testLevel U v) p.source ∧
    (∫ x, testLevel U v x ∂p.source) = mass p U v := by
  have he : testLevel U v = (U ⁻¹' Iic v).indicator (1 : ℝ → ℝ) := by
    ext x
    simp [testLevel,Set.indicator]
  have hm : MeasurableSet (U ⁻¹' Iic v) := hs measurableSet_Iic
  rw [he, integral_indicator_one hm,mass,cdf,Measure.real,Measure.real,Measure.map_apply hs measurableSet_Iic]
  exact ⟨(integrable_indicator_iff hm).mpr (integrable_const _).integrableOn,rfl⟩

theorem compare_sign (p : Parameters) (v : ℝ) (hm : Monotone U) (hs : Measurable T)
    (he : p.source.map T = p.source.map U) :
    ∃ c : ℝ, ∀ᵐ x ∂p.source, 0 ≤ (x-c)*(testLevel T v x-testLevel U v x) := by
  have hu := level_id hm.measurable p v
  have ht := level_id hs p v
  have heq : (∫ x, testLevel U v x ∂p.source) = ∫ x, testLevel T v x ∂p.source := by
    rw [hu.2,ht.2,mass,mass,he]
  by_cases hn : ∃ x, U x ≤ v
  · by_cases hy : ∃ y, v < U y
    · let D := {x | U x ≤ v}
      obtain ⟨y,hy⟩ := hy
      have hb : BddAbove D := ⟨y,fun x hx => le_of_not_ge (fun h => (not_le.mpr hy) ((hm h).trans hx))⟩
      refine ⟨sSup D,.of_forall fun x => ?_⟩
      unfold testLevel
      by_cases hx : U x ≤ v
      · have hc : x ≤ sSup D := le_csSup hb hx
        rw [if_pos hx]
        split <;> linarith
      have hc : sSup D ≤ x := csSup_le (show D.Nonempty from hn) (fun y hy =>
        le_of_not_ge fun h => hx ((hm h).trans hy))
      rw [if_neg hx]
      split <;> linarith
    push_neg at hy
    have hnon : 0 ≤ᵐ[p.source] testLevel U v-testLevel T v := by
      refine .of_forall fun x => ?_
      simp only [Pi.zero_apply,Pi.sub_apply,testLevel,if_pos (hy x)]
      split <;> norm_num
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnon (hu.1.sub ht.1)).mp
      (by simp only [Pi.sub_apply];rw [integral_sub hu.1 ht.1,heq,sub_self])
    refine ⟨0,?_⟩
    filter_upwards [h0] with x hx
    rw [show testLevel U v x = testLevel T v x from sub_eq_zero.mp hx,sub_self,mul_zero]
  push_neg at hn
  have hnon : 0 ≤ᵐ[p.source] testLevel T v-testLevel U v := by
    refine .of_forall fun x => ?_
    simp only [Pi.zero_apply,Pi.sub_apply,testLevel,if_neg (not_le.mpr (hn x))]
    split <;> norm_num
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnon (ht.1.sub hu.1)).mp
    (by simp only [Pi.sub_apply];rw [integral_sub ht.1 hu.1,heq,sub_self])
  refine ⟨0,?_⟩
  filter_upwards [h0] with x hx
  rw [show testLevel T v x = testLevel U v x from sub_eq_zero.mp hx,sub_self,mul_zero]
end Refit

end Wits.Gaussian.V13
