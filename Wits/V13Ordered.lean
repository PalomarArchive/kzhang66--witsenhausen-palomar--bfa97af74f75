/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Quantile

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
open Sharp
variable (p : Parameters) (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem uniform_cdf {t : ℝ} (_ht : 0 ≤ t) (ht' : t ≤ 1) : Sharp.U (Iic t) = ENNReal.ofReal t := by
  have h : Sharp.U = (volume : Measure ℝ).restrict (Ioc 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have he : Iic t ∩ Ioc 0 1 = Ioc 0 t :=
    Set.ext fun x => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht'⟩⟩
  rw [h,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Ioc,sub_zero]

theorem source_cdf (x : ℝ) : cdf p.source x = rankP p x := by
  have he : (rankP p) ⁻¹' Iic (rankP p x) = Iic x :=
    Set.ext fun _ => (rank_strict p).le_iff_le
  obtain ⟨h0,h1⟩ := rank_mem p x
  have hp := uniform_cdf h0.le h1.le
  rw [← (rank_push p).map_eq,Measure.map_apply (rank_cont p).measurable measurableSet_Iic,he] at hp
  rw [cdf,Measure.real,hp,ENNReal.toReal_ofReal h0.le]

theorem ordered_law : p.source.map (ordered p ν) = ν := by
  apply Measure.ext_of_Iic
  intro v
  have he : ordered p ν ⁻¹' Iic v = rankP p ⁻¹' Iic (cdf ν v) :=
    Set.ext fun x => inv_iff ν (rank_mem p x) v
  rw [Measure.map_apply (ordered_mono ν p).measurable measurableSet_Iic,he,
    ← Measure.map_apply (rank_cont p).measurable measurableSet_Iic,(rank_push p).map_eq,
    uniform_cdf (show 0 ≤ cdf ν v from measureReal_nonneg) (show cdf ν v ≤ 1 from measureReal_le_one),
    cdf,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem ordered_signal (hi : Integrable (fun x => x^2) ν) : Signal p (ordered p ν) := by
  have hm := (ordered_mono ν p).measurable
  rw [← ordered_law p ν] at hi
  exact ⟨hm,hi.comp_measurable hm⟩

theorem assigned_le (hm : Monotone T) (x : ℝ) : ordered p (p.source.map T) x ≤ T x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  rw [ordered,inv_iff _ (rank_mem p x),← source_cdf p,cdf,cdf,Measure.real,Measure.real,
    Measure.map_apply hm.measurable measurableSet_Iic]
  exact measureReal_mono (fun _ hx => hm hx)

theorem unique_order (hm : Monotone T) (ht : Signal p T) :
    ordered p (p.source.map T) =ᵐ[p.source] T := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hi : Integrable (fun x => x^2) (p.source.map T) :=
    (integrable_map_measure (by fun_prop) ht.1.aemeasurable).mpr ht.2
  have hl := ordered_signal p _ hi
  have hs (S : ℝ → ℝ) (h : Signal p S) : Integrable S p.source := by
    apply (h.2.add (integrable_const (1:ℝ))).mono' h.1.aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.add_apply,Real.norm_eq_abs]
    nlinarith [sq_abs (S x),sq_nonneg (|S x|-1)]
  have he : (∫ x, ordered p (p.source.map T) x ∂p.source) = ∫ x, T x ∂p.source := by
    have hf (S : ℝ → ℝ) (h : Measurable S) : (∫ x, x ∂p.source.map S) = ∫ x, S x ∂p.source :=
      integral_map h.aemeasurable measurable_id.aestronglyMeasurable
    rw [← hf _ hl.1,← hf _ ht.1,ordered_law]
  have hi' := (hs _ ht).sub (hs _ hl)
  have hn : 0 ≤ᵐ[p.source] T - ordered p (p.source.map T) :=
    .of_forall fun x => sub_nonneg.mpr (assigned_le p hm x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi').mp
    (by simp only [Pi.sub_apply]; rw [integral_sub (hs _ ht) (hs _ hl), he, sub_self])
  filter_upwards [hz] with x hx
  exact (sub_eq_zero.mp hx).symm
end Refit

end Wits.Gaussian.V13
