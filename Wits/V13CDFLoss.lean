/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FluxInt
public import Wits.V13Pay

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def G (p : Parameters) (A B : ℝ → ℝ) (ν : Measure ℝ) :=
  (∫ v, defect p A v ∂ν) +
    2*p.k^2*(∫ v, debit p (cdf ν v) (mass p B v))

def CDFsq (p : Parameters) (B : ℝ → ℝ) (ν : Measure ℝ) (v : ℝ) :=
  (cdf ν v-mass p B v)^2

namespace Response
variable (h : Response p A B) {ν : Measure ℝ} [IsProbabilityMeasure ν]
include h

theorem integrable_debit (hi : Integrable (fun x => x^2) ν) :
    Integrable (fun v => debit p (cdf ν v) (mass p B v)) := by
  apply (h.flux_int (ordered_signal p ν hi)).integral_prod_right.congr
  exact .of_forall (h.flux_integral ν)

theorem integrable_defect (hi : Integrable (fun x => x^2) ν) :
    Integrable (defect p A) ν := by
  have he := h.defect_int (ordered_signal p ν hi)
  rw [← ordered_law p ν]
  exact (integrable_map_measure h.defect_cont.aestronglyMeasurable
    (ordered_mono ν p).measurable.aemeasurable).mpr he

theorem integrated_law (hi : Integrable (fun x => x^2) ν) :
    orderedLoss p A B ν = G p A B ν := by
  have he : (∫ x, defect p A (Refit.ordered p ν x) ∂p.source) = ∫ v, defect p A v ∂ν := by
    rw [← integral_map (ordered_mono ν p).measurable.aemeasurable
      h.defect_cont.aestronglyMeasurable,ordered_law]
  rw [orderedLoss,h.integrated (ordered_signal p ν hi),he,G]
  simp_rw [h.flux_integral ν]

theorem cdf_mono_bound (hi : Integrable (fun x => x^2) ν) :
    Integrable (CDFsq p B ν) ∧
    slope p/2*(∫ v, CDFsq p B ν v) ≤ ∫ v, debit p (cdf ν v) (mass p B v) := by
  have hl (v : ℝ) : slope p/2*CDFsq p B ν v ≤ debit p (cdf ν v) (mass p B v) :=
    debit_lower p (ξ := cdf ν v) ⟨measureReal_nonneg, measureReal_le_one⟩ (h.mass_between v)
  have hm : Measurable (CDFsq p B ν) := ((cdf_mono ν).measurable.sub h.mass_mono.measurable).pow_const _
  have h0 := slope_positive p
  have hd := h.integrable_debit hi
  have hc : Integrable (CDFsq p B ν) := by
    apply (hd.div_const (slope p/2)).mono' hm.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ CDFsq p B ν v from sq_nonneg _)]
    exact (le_div_iff₀' (by positivity)).mpr (hl v)
  rw [← integral_const_mul]
  exact ⟨hc, integral_mono (hc.const_mul _) hd hl⟩

theorem E4 (hi : Integrable (fun x => x^2) ν) :
    p.cost (Refit.ordered p ν) (p.fit A)-p.cost B (p.fit A) = G p A B ν ∧
    p.k^2*p.σ*Real.sqrt (2*Real.pi)*(∫ v, (cdf ν v-mass p B v)^2) ≤ G p A B ν := by
  refine ⟨h.integrated_law hi,?_⟩
  have hn : 0 ≤ ∫ v, defect p A v ∂ν := integral_nonneg (fun v => h.defect_nn v)
  have hh := mul_le_mul_of_nonneg_left (h.cdf_mono_bound hi).2 (show 0 ≤ 2*p.k^2 by positivity)
  unfold G
  unfold slope CDFsq at hh
  linarith only [hn,hh]
end Response
end Refit

end Wits.Gaussian.V13
