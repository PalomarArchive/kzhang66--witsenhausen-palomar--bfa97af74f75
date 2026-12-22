/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Covariance

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
namespace Response
variable (h : Response p A B) {ν : Measure ℝ} [IsProbabilityMeasure ν]
include h

theorem envelope_charge (v : ℝ) :
    0 ≤ defect p A v ∧ (0 < defect p A v ↔
      minor p A v < H (p.k^2) (R (p.fit A)) v) :=
  ⟨h.defect_nn v,sub_pos⟩

theorem crossing_charge (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℝ) :
    0 ≤ debit p (cdf ν v) (mass p B v) ∧
    (0 < debit p (cdf ν v) (mass p B v) ↔ cdf ν v ≠ mass p B v) := by
  have hi := debit_lower p (ξ := cdf ν v) ⟨measureReal_nonneg, measureReal_le_one⟩ (h.mass_between v)
  have hs := slope_positive p
  refine ⟨le_trans (by positivity) hi, ?_⟩
  constructor
  · intro hh he
    rw [he,debit,intervalIntegral.integral_same] at hh
    exact lt_irrefl _ hh
  intro hn
  exact lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) hi

theorem loss_terms (hi : Integrable (fun v => v^2) ν) :
    Integrable (defect p A) ν ∧
    Integrable (fun v => debit p (cdf ν v) (mass p B v)) ∧
    0 ≤ (∫ v, defect p A v ∂ν) ∧
    0 ≤ 2*p.k^2*(∫ v, debit p (cdf ν v) (mass p B v)) :=
  ⟨h.integrable_defect hi,h.integrable_debit hi,integral_nonneg h.defect_nn,
    mul_nonneg (by positivity) (integral_nonneg fun v => (h.crossing_charge ν v).1)⟩
end Response
end Refit

end Wits.Gaussian.V13
