/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotCuts

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

open Sharp
variable {C : Finset ℚ} {n : ℕ}

theorem rank_band (p : Parameters) (hab : a ≤ b)
    (hx : ∀ x ∈ s, rankP p x ∈ Icc a b) : p.source.real s ≤ b-a := by
  have he := (rank_push p).measure_preimage (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  apply le_trans (measureReal_mono (show s ⊆ rankP p ⁻¹' Icc a b from fun x h => hx x h))
  rw [Measure.real,he,Sharp.U,Measure.restrict_apply measurableSet_Icc]
  refine (measureReal_mono (μ := volume) (inter_subset_left (s := Icc a b) (t := unitI)) measure_Icc_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc_of_le hab]

def divides (p : Parameters) (C : Finset ℚ) (n : ℕ) (a : ℝ) :=
  ∀ j : ℕ, 0 < j → j < n → ∃ q ∈ C, (j:ℝ)/n < rankP p q ∧ rankP p q < (j:ℝ)/n+a

theorem overlay_mass (h : divides p C n a) (hn : 0 < n) (ha : 0 < a) (j : ↥C → Bool) :
    p.source.real (region C j) ≤ 1/(n:ℝ)+a := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_contra! hb
  have step (i : ℕ) (hi : i < n) : ∀ x ∈ region C j, (i:ℝ)/n ≤ rankP p x := by
    induction i with
    | zero => simpa using fun x (_ : x ∈ region C j) => (rank_mem p x).1.le
    | succ i ih =>
      obtain ⟨q,hq,ht,hu⟩ := h (i+1) (Nat.succ_pos _) hi
      intro x hx
      by_contra! hn
      have hxq := (rank_strict p).lt_iff_lt.mp (hn.trans ht)
      have hh := rank_band (s := region C j) p
        (show (i:ℝ)/n ≤ ((i+1:ℕ):ℝ)/n+a by
          push_cast;rw [add_div];linarith [one_div_pos.mpr hn'])
        (fun y hy => ⟨ih (by omega) _ hy, ((rank_strict p).monotone
          ((on_side hx hy q hq).mp hxq.le)).trans hu.le⟩)
      push_cast at hh
      rw [add_div] at hh
      linarith
  have ht := rank_band (s := region C j) p
    (show ((n-1:ℕ):ℝ)/n ≤ 1 by
      rw [div_le_iff₀ hn',one_mul]
      exact_mod_cast Nat.sub_le n 1)
    (fun x hx => ⟨step (n-1) (by omega) x hx,(rank_mem p x).2.le⟩)
  rw [Nat.cast_sub hn,Nat.cast_one,sub_div,div_self hn'.ne'] at ht
  linarith

theorem rational_overlay (p : Parameters) (C : Finset ℚ) (hn : 0 < n) (ha : 0 < a) :
    ∃ D : Finset ℚ, C ⊆ D ∧ D.card ≤ C.card+(n-1) ∧ divides p D n a ∧
      ∀ j, p.source.real (region D j) ≤ 1/(n:ℝ)+a := by
  have h (j : Fin (n-1)) : ∃ q : ℚ, q ∉ C ∧ ((j.val+1:ℕ):ℝ)/n < rankP p q ∧
      rankP p q < ((j.val+1:ℕ):ℝ)/n+a := by
    apply cut_near p C _ ha
    have hh : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨by positivity,(div_lt_iff₀ hh).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (show j.val+1 < n by omega)
  choose f hf using h
  let D := C ∪ Finset.univ.image f
  have hd : divides p D n a := by
    intro j hj hj'
    let i : Fin (n-1) := ⟨j-1,by omega⟩
    refine ⟨f i,Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)),?_⟩
    simpa only [i,Nat.sub_add_cancel hj] using (hf i).2
  refine ⟨D,Finset.subset_union_left,?_,hd,overlay_mass hd hn ha⟩
  apply (Finset.card_union_le C _).trans
  exact Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _
end Knots

end Wits.Gaussian.V13
