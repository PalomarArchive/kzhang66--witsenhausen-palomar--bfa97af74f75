/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpRank

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

open Central
def U := (volume : Measure ℝ).restrict unitI
instance finiteU : IsFiniteMeasure U := by unfold U unitI;infer_instance

theorem rank_push (p : Parameters) : MeasurePreserving (rankP p) p.source U := by
  have hm := (rank_cont p).measurable
  refine ⟨hm,Measure.ext ?_⟩
  intro A hA
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have hi : Integrable (fun x => f (rankP p x)) p.source := by
    apply (integrable_const 1).mono' (hf.comp hm).aestronglyMeasurable
    filter_upwards with x
    by_cases hh : rankP p x ∈ A <;> simp [f,hh]
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (rankP p) (dens p x) univ x :=
    fun x _ => (rank_D p x).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    (rank_strict p).injective.injOn f
  have hp (x : ℝ) : |dens p x| = dens p x := abs_of_nonneg (gaussianPDFReal_nonneg ..)
  simp only [image_univ,rank_range,hp,smul_eq_mul,setIntegral_univ] at he
  letI : IsProbabilityMeasure (p.source.map (rankP p)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (p.source.map (rankP p)).real A = U.real A
  rw [← integral_indicator_one hA,← integral_indicator_one hA]
  change (∫ x, f x ∂p.source.map (rankP p)) = _
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact ((to_density hi).2.symm.trans he.symm)

theorem quant_push (p : Parameters) : MeasurePreserving (quant p) U p.source := by
  refine ⟨quant_meas p,?_⟩
  rw [← (rank_push p).map_eq,Measure.map_map (quant_meas p) (rank_cont p).measurable,
    show quant p ∘ rankP p = id from funext (quant_rank p),Measure.map_id]

theorem transfer_U {f : ℝ → ℝ} (hf : Integrable f p.source) :
    Integrable (fun u => f (quant p u)) U ∧
    (∫ x, f x ∂p.source) = ∫ u, f (quant p u) ∂U := by
  refine ⟨((quant_push p).integrable_comp hf.aestronglyMeasurable).mpr hf,?_⟩
  have h := (quant_push p).map_eq
  have ha : AEStronglyMeasurable f (U.map (quant p)) := by rw [h];exact hf.aestronglyMeasurable
  exact (congrArg (fun μ => ∫ x, f x ∂μ) h.symm).trans
    (integral_map (quant_meas p).aemeasurable ha)

end Wits.Gaussian.Sharp
