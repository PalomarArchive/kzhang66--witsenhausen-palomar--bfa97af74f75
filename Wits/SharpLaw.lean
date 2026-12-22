/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveSelection
public import Wits.WeakLaw
public import Wits.GainSeries

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

theorem law_test_set (ha : Admissible p.source S d) {A : Set ℝ} (hA : MeasurableSet A) :
    (p.law id S).real A = ∫ y, A.indicator (fun _ => (1:ℝ)) y * p.obs S y := by
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have hs := ha.sig
  have hm : Measurable (Transfer.obs S) := by unfold Transfer.obs;fun_prop
  have hi : Integrable (fun w => g (Transfer.obs S w)) (p.source.prod noise) := by
    apply (integrable_const 1).mono' (hg.comp hm).aestronglyMeasurable
    filter_upwards with w
    by_cases hx : Transfer.obs S w ∈ A <;> simp [g,hx]
  rw [← integral_indicator_one hA]
  change (∫ y, g y ∂(p.source.prod noise).map (Transfer.obs S)) = _
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,Transfer.obs_eq hs hg hi]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [(obs_read ha y).2];rfl)

theorem same_law (ha : Admissible p.source S d) (ht : Admissible p.source T h)
    (hs : p.obs S = p.obs T) : p.source.map S = p.source.map T := by
  apply p.deconvolution ha.sig ht.sig
  letI : IsProbabilityMeasure (p.law id S) := (Measure.isProbabilityMeasure_map_iff (show Measurable (fun w : ℝ × ℝ => S w.1+id w.2) from
      (ha.sig.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (p.law id T) := (Measure.isProbabilityMeasure_map_iff (show Measurable (fun w : ℝ × ℝ => T w.1+id w.2) from
      (ht.sig.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance
  apply Measure.ext
  intro A hA
  have he : (p.law id S).real A = (p.law id T).real A := by
    rw [law_test_set ha hA,law_test_set ht hA,hs]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem range_mem (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (hs : p.obs S = p.obs T) : ∀ᵐ x ∂p.source, S x ∈ closure (range T) := by
  have hh : ∀ᵐ y ∂p.source.map S, y ∈ closure (range T) := by
    rw [same_law ha ht.1 hs]
    apply (ae_map_iff ht.1.sig.aemeasurable isClosed_closure.measurableSet).mpr
    exact .of_forall fun x => subset_closure (mem_range_self _)
  exact ae_of_ae_map ha.sig.aemeasurable hh

end Wits.Gaussian.Sharp
