/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Inside
public import Wits.V11Crossing

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Tail
open Refit

theorem self_best (ht : T ∈ p.canonical) : Response p T T :=
  ⟨signal_sq ht.1,signal_sq ht.1,(canonical_data ht).2.1⟩

theorem ordered_cdf_control (ht : T ∈ p.canonical) (hu : Signal p U) (hm : Monotone U) :
    Integrable (CDFsq p T (p.source.map U)) ∧
    p.k^2*slope p*(∫ v, CDFsq p T (p.source.map U) v) ≤ p.cost U (p.fit T)-p.optimum := by
  letI : IsProbabilityMeasure (p.source.map U) := (Measure.isProbabilityMeasure_map_iff hu.1.aemeasurable).mpr inferInstance
  have hv := (signal_moment p.source_moment.1 (fit_ok hu)).2.1
  have h := self_best ht
  refine ⟨(h.cdf_mono_bound hv).1,?_⟩
  obtain ⟨he,hl⟩ := h.E4 hv
  rw [fixed_congr h.input (ordered_signal p _ hv) hu (unique_order p hm hu),ht.2.1] at he
  rw [he,Refit.slope,← mul_assoc]
  exact hl

theorem coeff_L2 (ht : T ∈ p.canonical) (hu : Signal p U) (hm : Monotone U)
    (hb : 0 < b) (hc : b^2 = p.cost U (p.fit T)-p.optimum) (I : Set ℝ) :
    Integrable (fun v => coeff p I U T b v^2) ∧
    (∫ v, coeff p I U T b v^2) ≤ 1/(p.k^2*p.σ*Real.sqrt (2*Real.pi)) := by
  obtain ⟨hi,he⟩ := ordered_cdf_control ht hu hm
  have ht' := (self_best ht).strict.monotone
  have hle (v : ℝ) : coeff p I U T b v^2 ≤ CDFsq p T (p.source.map U) v/b^2 := by
    apply (le_div_iff₀' (by positivity)).mpr
    have hw := pow_le_pow_left₀ (by positivity) (coeff_bound hm ht' p I hb v) 2
    rw [mul_pow,sq_abs,sq_abs] at hw
    exact hw
  have hi' : Integrable (fun v => coeff p I U T b v^2) := by
    refine (hi.div_const (b^2)).mono' ?_ (.of_forall fun v => ?_)
    · exact ((((part_mono hm p I).measurable.sub (part_mono ht' p I).measurable).div_const b).pow_const (2:ℕ)).aestronglyMeasurable
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle v
  refine ⟨hi', (integral_mono hi' (hi.div_const (b^2)) hle).trans ?_⟩
  rw [integral_div,div_le_div_iff₀ (by positivity) (by have := p.Kpos; have := p.hs; positivity)]
  rw [one_mul,hc,mul_comm, mul_assoc (p.k^2)]
  exact he
end Tail

end Wits.Gaussian.V13
