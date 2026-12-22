/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainAsymptote
public import Wits.GainGaps

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Trace
variable {p : Parameters} {T : ℝ → ℝ}

def term (p : Parameters) (T : ℝ → ℝ) (c : jumps T) :=
  dens p c.1 * ∫ v in leftSignal T c.1..T c.1, p.excess (p.fit T) c.1 v

theorem piece (ht : T ∈ p.canonical) (c : jumps T) :
    term p T c = ∫ v in leftSignal T c.1..T c.1, charge p T c.1 v := by
  unfold term
  simp_rw [charge_eq ht]
  rw [intervalIntegral.integral_const_mul]

theorem term_integral (ht : T ∈ p.canonical) (c : jumps T) :
    term p T c = ∫ v in skipped T c.1, weight p T v := by
  rw [piece ht,intervalIntegral.integral_of_le (show leftSignal T c.1 ≤ T c.1 from
    le_of_lt c.2),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  rw [weight,cut_inside ht (show v ∈ skipped T c.1 from hv)]

theorem coefficient_series (ht : T ∈ p.canonical) :
    HasSum (term p T) (coeff p T) := by
  letI : Countable (jumps T) := (jumps_count ht).to_subtype
  have h : HasSum (fun c : jumps T => ∫ v in skipped T c.1, weight p T v)
      (∫ v in ⋃ c : jumps T, skipped T c.1, weight p T v) :=
    hasSum_integral_iUnion (fun _ => measurableSet_Ioo) (disjoint_skips ht)
      (weight_int ht).integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := weight p T) (fun _ hv => cut_zero ht hv)] at h
  rw [show term p T = _ from funext (term_integral ht)]
  exact h

theorem B_eq (ht : T ∈ p.canonical) : coeff p T = ∑' c : jumps T, term p T c :=
  (coefficient_series ht).tsum_eq.symm

theorem term_nn (ht : T ∈ p.canonical) (c : jumps T) : 0 ≤ term p T c := by
  rw [term_integral ht]
  exact setIntegral_nonneg measurableSet_Ioo (fun _ _ => charge_nn ht _ _)

theorem ramp_series (ht : T ∈ p.canonical) :
    Tendsto (fun L => L*(p.cost (Ramp.S T L) (p.fit T)-p.optimum)) atTop
      (𝓝 (∑' c : jumps T, term p T c)) := by
  rw [← B_eq ht]
  exact ramp_limit ht

end Wits.Gaussian.Gain
