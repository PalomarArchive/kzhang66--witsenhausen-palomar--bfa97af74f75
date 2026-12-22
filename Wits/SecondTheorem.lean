/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondBin
public import Wits.BoxConclusions
public import Wits.RemoteIrregular

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

open Dual TableBound
variable {p : Parameters} {T S h : ℝ → ℝ} {c : ℝ}

theorem cell_exists (hc : c ∈ Set.Ioo (-5.4:ℝ) 5.4) :
    ∃ k : ℕ, k < 270 ∧ |100*|c|-(2*(k:ℝ)+1)| ≤ 1 := by
  have h : |c| < 5.4 := abs_lt.mpr hc
  let k := ⌊50*|c|⌋₊
  have h1 : (k:ℝ) ≤ 50*|c| := Nat.floor_le (by positivity)
  have h2 : 50*|c| < (k:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨k,by exact_mod_cast (show (k:ℝ) < 270 by linarith),abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem second_switch (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) (hc : c ∈ Set.Ioo (-5.4:ℝ) 5.4) :
    ∃ r ∈ Set.Ioo (-18:ℝ) 18, r ≠ c ∧ 1/2 < T r-leftSignal T r := by
  by_contra! hn
  obtain ⟨k,hl,hj⟩ := cell_exists hc
  have h := across_bins (both_cont (bill_cont ht) c) k
    (fun _ hi _ hr => on_bin ht hk hk' hs hs' hc hn hj hi hr) 150 le_rfl
  rw [show ((150:ℕ):ℝ)/50 = 3 by norm_num,both_integral (bill_cont ht)] at h
  have h' := h.trans (local_debit ht (by linarith : c-12 ≤ c+12))
  exact not_le.mpr (strict_price hl) (h'.trans (uniform_upper hk' hs hs').le)

theorem theorem_3_1 (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    (∃ c ∈ Set.Ioo (-5.4:ℝ) 5.4, 1 < T c-leftSignal T c ∧
      ∃ r ∈ Set.Ioo (-18:ℝ) 18, r ≠ c ∧ 1/2 < T r-leftSignal T r) ∧
    ∃ a b, boundedGap (p.source.map T) a b ∧ 1 < b-a := by
  obtain ⟨c,hc,hu⟩ := center_switch ht hk hk' hs hs'
  exact ⟨⟨c,hc,hu,second_switch ht hk hk' hs hs' hc⟩,support_hole ht hk hk' hs hs'⟩

theorem all_optimal (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002) (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    (∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧
      ∃ c ∈ Set.Ioo (-5.4:ℝ) 5.4, 1 < T c-leftSignal T c ∧ ¬ ContinuousAt S c ∧
      ∃ r ∈ Set.Ioo (-18:ℝ) 18, r ≠ c ∧ 1/2 < T r-leftSignal T r ∧ ¬ ContinuousAt S r) ∧
    ∃ a b, boundedGap (p.source.map S) a b ∧ 1 < b-a := by
  obtain ⟨t,hf,hT⟩ := p.exact_optimal_rep ha ho
  have ht := (p.in_canonical hf).1
  obtain ⟨⟨c,hc,hu,r,hr,hne,hv⟩,hg⟩ := theorem_3_1 ht hk hk' hs hs'
  rw [Measure.map_congr hT.1]
  refine ⟨⟨_,ht,hT.1,c,hc,hu,fun h => ?_,r,hr,hne,hv,fun h => ?_⟩,hg⟩
  · rw [Remote.contact_at_continuity ht hT.1 h,sub_self] at hu
    norm_num at hu
  rw [Remote.contact_at_continuity ht hT.1 h,sub_self] at hv
  norm_num at hv

end Wits.Gaussian.Second
