/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
open Reference Trace
variable {T : ℝ → ℝ}

theorem classical_switches (ht : T ∈ classical.canonical) :
    ∀ᶠ s : ℝ in atTop,
      (∃ r ∈ Ioo s (2*s), 0.043*|r| < T r-leftSignal T r) ∧
      (∃ r ∈ Ioo (-2*s) (-s), 0.043*|r| < T r-leftSignal T r) := by
  have h := theorem_3_2 (by norm_num [classical]) (by norm_num [classical]) ht
  rw [show 1.075/classical.σ^2 = (0.043:ℝ) by norm_num [classical]] at h
  exact h

theorem infinitely_many (ht : T ∈ classical.canonical) :
    {r : ℝ | 0 < r ∧ 0.043*|r| < T r-leftSignal T r}.Infinite ∧
    {r : ℝ | r < 0 ∧ 0.043*|r| < T r-leftSignal T r}.Infinite := by
  constructor
  · intro hf
    obtain ⟨B,hB⟩ := hf.bddAbove
    obtain ⟨s,⟨⟨r,hr,he⟩,_⟩,hs,hb⟩ := ((classical_switches ht).and
      ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop B))).exists
    exact (not_le.mpr (hb.trans hr.1)) (hB (show 0 < r ∧ _ from ⟨hs.trans hr.1,he⟩))
  intro hf
  obtain ⟨B,hB⟩ := hf.bddBelow
  obtain ⟨s,⟨_,⟨r,hr,he⟩⟩,hs,hb⟩ := ((classical_switches ht).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (-B)))).exists
  have hr' : r < 0 := by linarith [hr.2]
  exact (not_le.mpr (show r < B by linarith [hr.2])) (hB (show r < 0 ∧ _ from ⟨hr',he⟩))

/-- At genuine optimal switches of the classical model, the unrestricted
    implication fails arbitrarily far out. No central-jump premise. -/
theorem remote_trial_failure (hT : pair classical T) (B : ℝ) :
    ∃ r > B, 1 < T r-leftSignal T r ∧
      (∃ p₀ : ℝ, p₀ < -1 ∧ ¬ test classical T r 1 (-1) p₀) ∧
      ∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ → test classical T r 1 z₀ p₀ := by
  have ht : T ∈ classical.canonical := ⟨hT.1,hT.2.1,hT.2.2.1⟩
  obtain ⟨s,⟨⟨r,hr,he⟩,_⟩,hs,hb⟩ := ((classical_switches ht).and
    ((eventually_gt_atTop (25:ℝ)).and (eventually_gt_atTop B))).exists
  have h1 : 1 < T r-leftSignal T r := by linarith [le_abs_self r,hr.1]
  exact ⟨r,hb.trans hr.1,h1,trial_exact classical hT zero_lt_one h1.le⟩

theorem not_all_switches_unsigned :
    ¬ (∀ T, pair classical T → ∀ r : ℝ, 1 < T r-leftSignal T r →
      ∀ p₀ : ℝ, test classical T r 1 (-1) p₀) := by
  intro hc
  obtain ⟨T,hT⟩ := pair_exists classical
  obtain ⟨r,_,hr,⟨p₀,_,hn⟩,_⟩ := remote_trial_failure hT 0
  exact hn (hc T hT r hr p₀)
end Wits.Gaussian.Remote
