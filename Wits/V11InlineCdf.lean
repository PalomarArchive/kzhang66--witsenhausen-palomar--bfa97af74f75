/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineSupport

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
def cdfS (p : Parameters) (T : ℝ → ℝ) (v : ℝ) := (p.source.map T).real (Iic v)

theorem cdf_difference (ht : T ∈ p.canonical) (ha : supports (p.source.map T) a)
    (hb : supports (p.source.map T) b) (hab : a ≤ b) :
    cdfS p T b - cdfS p T a = ∫ v in a..b, signalDensity p T v := by
  rw [intervalIntegral.integral_of_le hab,← signal_interval ht ha hb hab,cdfS,cdfS,
    ← measureReal_diff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
  congr 1
  ext x
  simp [and_comm]

theorem analytic_signal_pdf (ht : T ∈ p.canonical) {v : ℝ}
    (hv : v ∈ interior {z | supports (p.source.map T) z}) :
    AnalyticAt ℝ (signalDensity p T) v ∧ HasDerivAt (cdfS p T) (signalDensity p T v) v ∧
      0 ≤ signalDensity p T v := by
  have ho : {z | supports (p.source.map T) z} ∈ 𝓝 v := mem_interior_iff_mem_nhds.mp hv
  have h0 : supports (p.source.map T) v := mem_of_mem_nhds ho
  have hc : Continuous (signalDensity p T) :=
    continuous_iff_continuousAt.mpr fun x => (signal_density_analytic ht x).continuousAt
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable v v)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := v))).const_add (cdfS p T v)
  have he : HasDerivAt (cdfS p T) (signalDensity p T v) v := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [ho] with x hx
    rcases le_total v x with h|h
    · linarith only [cdf_difference ht h0 hx h]
    rw [intervalIntegral.integral_symm]
    linarith only [cdf_difference ht hx h0 h]
  refine ⟨signal_density_analytic ht _,he,?_⟩
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp he).mono_left (nhdsGT_le_nhdsNE v))
  filter_upwards [self_mem_nhdsWithin] with x hx
  change v < x at hx
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr hx.le))) (sub_nonneg.mpr hx.le)
end Inline

end Wits.Gaussian.V11
