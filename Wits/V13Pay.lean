/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Flow

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
open Sharp
def charge (p : Parameters) (θ ξ u : ℝ) :=
  (quant p θ-quant p u)*((if u ≤ θ then (1:ℝ) else 0)-(if u ≤ ξ then 1 else 0))

theorem charge_swap (p : Parameters) (θ ξ : ℝ) : charge p θ ξ = fun u => -charge p ξ θ u +
    (quant p θ-quant p ξ)*((if u ≤ θ then (1:ℝ) else 0)-(if u ≤ ξ then 1 else 0)) := by
  funext u
  unfold charge
  ring

theorem charge_forward {θ ξ : ℝ} (h : θ ≤ ξ) (F : ℝ → ℝ) :
    (fun u => (F θ-F u)*((if u ≤ θ then (1:ℝ) else 0)-(if u ≤ ξ then 1 else 0))) =
      (Ioc θ ξ).indicator (fun u => F u-F θ) := by
  funext u
  by_cases h₁ : u ≤ θ
  · simp [h₁,h₁.trans h,not_lt.mpr h₁]
  simp [h₁,lt_of_not_ge h₁,Set.indicator]
  split <;> simp

theorem charge_integral (p : Parameters) {θ ξ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    (∫ t, charge p θ ξ t ∂Sharp.U) = debit p ξ θ := by
  have hU : Sharp.U = (volume : Measure ℝ).restrict (Ioc 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (f : ℝ → ℝ) :
      (∫ t, (Ioc a b).indicator f t ∂Sharp.U) = (∫ t in Ioc a b, f t) := by
    rw [integral_indicator measurableSet_Ioc,hU,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hb)]
  rcases le_total θ ξ with h|h
  · have he : charge p θ ξ = (Ioc θ ξ).indicator (fun u => quant p u - quant p θ) :=
      charge_forward h (quant p)
    rw [he,hi hθ.1 hξ.2,debit,intervalIntegral.integral_of_le h]
  have he : charge p θ ξ = (Ioc ξ θ).indicator (fun u => quant p θ - quant p u) := by
    funext u
    by_cases hu : u ≤ ξ
    · simp [charge,hu,hu.trans h,not_lt.mpr hu]
    simp [charge,hu,lt_of_not_ge hu,Set.indicator]
  rw [he,hi hξ.1 hθ.2,debit,intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,
    ← integral_neg]
  simp only [neg_sub]

namespace Response
variable (h : Response p A B)
include h
theorem flux_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℝ) :
    (∫ x, flux p B (Refit.ordered p ν) (x,v) ∂p.source) =
    debit p (cdf ν v) (mass p B v) := by
  have ht := h.mass_between v
  letI : IsProbabilityMeasure (p.source.map B) := (Measure.isProbabilityMeasure_map_iff h.output.1.aemeasurable).mpr inferInstance
  rw [← charge_integral p (ξ := cdf ν v) (Ioo_subset_Icc_self ht) ⟨measureReal_nonneg,measureReal_le_one⟩,
    ← (rank_push p).map_eq,integral_map (rank_cont p).measurable.aemeasurable
      (by
        apply Measurable.aestronglyMeasurable
        unfold charge
        exact (measurable_const.sub (quant_meas p)).mul
          ((measurable_const.ite measurableSet_Iic measurable_const).sub
            (measurable_const.ite measurableSet_Iic measurable_const)))]
  apply integral_congr_ae
  filter_upwards [unique_order p h.strict.monotone h.output] with x hx
  simp only [flux,diffInd,state,charge,quant_rank,← hx,Refit.ordered,
    inv_iff _ (rank_mem p x),mass]
end Response
end Refit

end Wits.Gaussian.V13
