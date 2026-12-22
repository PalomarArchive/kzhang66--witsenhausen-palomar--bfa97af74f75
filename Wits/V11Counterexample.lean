/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxConclusions
public import Wits.RemoteClassical

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open Trace Reference

theorem lemma_S4_5_false : ¬ unrestrictedClaim := TableBound.unsigned_false

theorem failure_size (V : ℝ) :
    let t := 1/(144*(|V|+1))
    let p₀ := -(1+t)
    p₀ < -1 ∧ (∀ z ∈ Icc (-5:ℝ) (-1), p₀+Real.exp (1*(z-(-1))) < 0) ∧
    |V|+1 ≤ Trace.lower 1 p₀ (-1) := by
  let t := 1/(144*(|V|+1))
  have ht : 0 < t := by unfold t; positivity
  have h2 : t ≤ 1/2 := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [abs_nonneg V]
  have he : 1/(144*t) = |V|+1 := by unfold t; field_simp
  dsimp only
  refine ⟨by change -(1+t) < -1;linarith,fun z hz => ?_,?_⟩
  · have hl := Real.exp_le_one_iff.mpr (show 1*(z-(-1)) ≤ 0 by linarith [hz.2])
    change -(1+t)+Real.exp (1*(z-(-1))) < 0
    linarith
  · simpa only [one_mul] using he.symm.le.trans (blow_up one_pos ht h2)

theorem actual_trace_witness :
    ∃ T, pair classical T ∧
      ∀ a : ℝ, ∃ r > a, 1 < T r - leftSignal T r ∧
        (∃ p₀ : ℝ, p₀ < -1 ∧ 1*p₀ ≤ Trace.U classical.source (Iic r) T (T r) (-1) ∧
          (∀ z ∈ Icc (-5:ℝ) (-1), p₀+Real.exp (1*(z-(-1))) < 0) ∧
          R (classical.fit T) (T r) < Trace.lower 1 p₀ (-1)) ∧
        ∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ → test classical T r 1 z₀ p₀ := by
  obtain ⟨T,hT⟩ := pair_exists classical
  refine ⟨T,hT,fun a => ?_⟩
  obtain ⟨r,hr,hg,⟨p₀,hp,hbad⟩,hok⟩ := Remote.remote_trial_failure hT a
  unfold test at hbad
  push_neg at hbad
  refine ⟨r,hr,hg,⟨p₀,hp,hbad.1,fun z hz => ?_,hbad.2⟩,hok⟩
  linarith [Real.exp_le_one_iff.mpr (show 1*(z-(-1)) ≤ 0 by linarith [hz.2])]

end Wits.Gaussian.V11
