/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CompareMeans
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section
/- Identify the Gaussian ratio with the library conditional expectation.
   First prove the defining integral equality against all observation events. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

theorem hmeas (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) :
    Measurable (H μ U) := by
  haveI : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  exact (post_cont (μ.map U)).measurable.comp ((hu.comp measurable_fst).add measurable_snd)

theorem noise_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (est μ U noz) (μ.prod noise) ∧
    (∫ p in obs U ⁻¹' s, est μ U noz p ∂μ.prod noise) =
      ∫ p in obs U ⁻¹' s, p.2 ∂μ.prod noise := by
  have hn : Measurable (noz (Ω := Ω)) := measurable_snd
  have hi : Integrable (noz (Ω := Ω)) (μ.prod noise) := by simpa only [pow_one] using! (snd_moment μ 1).1
  have hμ : μ ≠ 0 := Measure.measure_univ_pos.mp (by simp)
  have hq := (contract hμ hu hn hi (snd_moment μ 2).1).1
  have ie := ((memLp_two_iff_integrable_sq (mest μ hu hn).aestronglyMeasurable).mpr hq).integrable
    (by norm_num)
  have hY : Measurable (obs U) := (hu.comp measurable_fst).add measurable_snd
  have hset := hs.preimage hY
  refine ⟨ie,?_⟩
  change _ = ∫ p in obs U ⁻¹' s, noz p ∂μ.prod noise
  rw [← integral_indicator hset,← integral_indicator hset]
  have eq : (obs U ⁻¹' s).indicator (est μ U noz) = fun p => (s.indicator (cond μ U noz)) (obs U p) := by
    ext p;by_cases e : obs U p ∈ s <;> simp [e,est]
  have ie' := ie.indicator hset
  rw [eq] at ie' ⊢
  rw [obs_eq hu ((mcond μ hu hn).indicator hs) ie',
    lift_eq hu (hn.indicator hset) (hi.indicator hset)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy,cond,div_mul_cancel₀ _ (dp hμ hu y).ne']
    unfold lift
    apply integral_congr_ae
    filter_upwards with x
    have he : (x,y-U x) ∈ obs U ⁻¹' s := by simp [obs,hy]
    simp only [wt,indicator_of_mem he]
  · rw [indicator_of_notMem hy,zero_mul,lift]
    have e (x : Ω) : wt U ((obs U ⁻¹' s).indicator noz) (x,y) = 0 := by
      have hn' : (x,y-U x) ∉ obs U ⁻¹' s := by simp [obs,hy]
      rw [wt,indicator_of_notMem hn',zero_mul]
    simp only [e,integral_zero]

theorem mean_integral (hu : Measurable U) (hi : Integrable (fun x => U x^2) μ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (H μ U) (μ.prod noise) ∧
    (∫ p in obs U ⁻¹' s, H μ U p ∂μ.prod noise) =
      ∫ p in obs U ⁻¹' s, U p.1 ∂μ.prod noise := by
  obtain ⟨ie,he⟩ := noise_integral μ hu hs
  have iu := ((memLp_two_iff_integrable_sq
    (hu.comp (measurable_fst (β := ℝ))).aestronglyMeasurable).mpr (fmoment μ 2 hi).1).integrable
    (by norm_num)
  have iz' : Integrable (fun p : Ω × ℝ => p.2) (μ.prod noise) := by simpa using (snd_moment μ 1).1
  have eq : H μ U = fun p => U p.1 + p.2 - est μ U noz p := funext (posterior_noise μ hu)
  rw [eq]
  have iy : Integrable (fun p => U p.1+p.2) (μ.prod noise) := iu.add iz'
  have ix : Integrable (fun p : Ω × ℝ => U p.1) (μ.prod noise) := iu
  exact ⟨iy.sub ie,by rw [integral_sub iy.restrict ie.restrict,integral_add ix.restrict iz'.restrict,he,
    add_sub_cancel_right]⟩

variable {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {X : α → Ω × ℝ}
theorem conditional_mean (hX : Measurable X) (hx : ν.map X = μ.prod noise)
    (hu : Measurable U) (hi : Integrable (fun x => U x^2) μ) :
    (H μ U ∘ X) =ᵐ[ν] ν[(fun x => U (X x).1) | MeasurableSpace.comap (obs U ∘ X) inferInstance] := by
  have hY : Measurable (obs U) := (hu.comp measurable_fst).add measurable_snd
  have hb := hY.comp hX
  have hd : MeasurePreserving X ν (μ.prod noise) := ⟨hX,hx⟩
  have h1 : Measurable (fun p : Ω × ℝ => U p.1) := hu.comp measurable_fst
  have i1 : Integrable (fun p : Ω × ℝ => U p.1) (μ.prod noise) :=
    ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr (fmoment μ 2 hi).1).integrable
      (by norm_num)
  have hm := hmeas μ hu
  haveI : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  apply ae_eq_condExp_of_forall_setIntegral_eq hb.comap_le
    ((hd.integrable_comp h1.aestronglyMeasurable).mpr i1)
  · exact fun _ _ _ => ((hd.integrable_comp hm.aestronglyMeasurable).mpr
      (mean_integral hu hi MeasurableSet.univ).1).integrableOn
  · rintro _ ⟨s,hs,rfl⟩ _
    have ht := hs.preimage hY
    have he := (mean_integral hu hi hs).2
    rw [← hx,Measure.restrict_map hX ht,
      integral_map hX.aemeasurable hm.aestronglyMeasurable,
      integral_map hX.aemeasurable h1.aestronglyMeasurable] at he
    exact he
  · have hm' : Measurable[MeasurableSpace.comap (obs U ∘ X) inferInstance] (obs U ∘ X) :=
      fun _ hs => ⟨_,hs,rfl⟩
    exact ((post_cont (μ.map U)).measurable.comp hm').aestronglyMeasurable
end Wits.Gaussian.Transfer
