/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxBound
public import Wits.BoxEndpoints
public import Wits.GainSelection
public import Wits.CentralFirst

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000

open Dual Trace Reference Gain
variable {p : Parameters} {T : ℝ → ℝ}

theorem feasible_pair (hk : p.k ≤ 0.2002) (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    Admissible p.source (send p signals0 signals) (table decoder0 decoder) ∧
    p.cost (send p signals0 signals) (table decoder0 decoder) < 0.167754 :=
  ⟨table_pair _ _ _ _ _,bound_pair hk hs hs' signals_ordered decoder_ordered
    endpoint_499800 endpoint_500200⟩

theorem uniform_upper (hk : p.k ≤ 0.2002) (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    p.optimum < 0.167754 := by
  obtain ⟨ha,hc⟩ := feasible_pair hk hs hs'
  exact lt_of_le_of_lt (cost_lower p.Kpos ha) hc

theorem theorem_5_3 (p : Parameters) :
    Tendsto (fun L => L*(best p L-p.optimum)) atTop (𝓝 (Bstar p)) ∧
    (∃ T ∈ p.canonical, coeff p T = Bstar p) ∧
    (0 < Bstar p ↔ ∀ T ∈ p.canonical, (jumps T).Nonempty) ∧
    (0.1998 ≤ p.k → p.k ≤ 0.2002 → 4.998 ≤ p.σ → p.σ ≤ 5.002 → ∀ L : ℝ, 0 ≤ L →
      min 0.002 (0.017/(1+L)) ≤ best p L-p.optimum) := by
  obtain ⟨hl,ha,hj⟩ := sharp p
  refine ⟨hl,ha,hj,fun hk hk' hs hs' L hL => eq_gainfinite hk hk' hs hs' hL ?_⟩
  linarith only [uniform_upper hk' hs hs']

theorem center_switch (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    ∃ r ∈ Set.Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r :=
  Central.first_jump ht hk hk' hs hs' (uniform_upper hk' hs hs')

theorem support_hole (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    ∃ a b, boundedGap (p.source.map T) a b ∧ 1 < b-a := by
  obtain ⟨r,_,hr⟩ := center_switch ht hk hk' hs hs'
  refine ⟨_,_,(p.signal_gaps ht.1 ht.2.1 ht.2.2 _ _).mpr ?_,hr⟩
  exact ⟨sub_pos.mp (zero_lt_one.trans hr),r,rfl,rfl⟩

theorem actual_center : centralClaim := by
  intro T hT
  have ht : T ∈ Reference.classical.canonical := ⟨hT.1,hT.2.1,hT.2.2.1⟩
  apply center_switch ht <;> norm_num [Reference.classical]

theorem unsigned_false : ¬ unrestrictedClaim := fun he => incompatible_v8 ⟨actual_center,he⟩

theorem central_failure (hT : pair Reference.classical T) :
    ∃ r ∈ Set.Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r ∧
      (∃ p₀ : ℝ, p₀ < -1 ∧ ¬ test Reference.classical T r 1 (-1) p₀) ∧
      ∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ → test Reference.classical T r 1 z₀ p₀ := by
  obtain ⟨r,hr,hg⟩ := actual_center T hT
  exact ⟨r,hr,hg,trial_exact _ hT zero_lt_one hg.le⟩

end Wits.Gaussian.TableBound
