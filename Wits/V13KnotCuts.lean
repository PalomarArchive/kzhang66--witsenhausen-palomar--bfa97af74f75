/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotStage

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
def address (C : Finset ℚ) (x : ℝ) (i : ↥C) : Bool := decide (x ≤ (i.val:ℝ))
def region (C : Finset ℚ) (j : ↥C → Bool) : Set ℝ := {x | address C x = j}
theorem on_side {C : Finset ℚ} {j : ↥C → Bool} (hx : x ∈ region C j) (hy : y ∈ region C j)
    (i : ℚ) (hi : i ∈ C) : x ≤ (i:ℝ) ↔ y ≤ (i:ℝ) := by
  have he := congrFun ((show address C x = j from hx).trans (show address C y = j from hy).symm)
    (⟨i,hi⟩ : ↥C)
  simpa [address] using he

theorem connected (C : Finset ℚ) (j : ↥C → Bool) : OrdConnected (region C j) := by
  rw [ordConnected_def]
  intro x hx y hy t ht
  have he : address C t = address C x := by
    ext i
    simp only [address,decide_eq_decide]
    exact ⟨fun h => ht.1.trans h,fun h => ht.2.trans ((on_side hx hy i.val i.property).mp h)⟩
  exact he.trans hx

def centroid (p : Parameters) (s : Set ℝ) := (∫ x in s, x ∂p.source) / p.source.real s
theorem centroid_mean (p : Parameters) (s : Set ℝ) : mean p s (centroid p s) := by
  rw [mean,centroid]
  by_cases h : p.source.real s = 0
  · have hz : p.source s = 0 := (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
    rw [h,zero_mul,Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
  rw [mul_div_cancel₀ _ h]

def partition (p : Parameters) (C : Finset ℚ) : Partition p (↥C → Bool) where
  cell := region C
  center := fun j => centroid p (region C j)
  meas j := (connected C j).measurableSet
  interval := connected C
  disjoint x := ⟨address C x,rfl,fun _ hi => Eq.symm hi⟩
  centroid j := centroid_mean p (region C j)

theorem avoid (C : Finset ℚ) (ha : a < b) : ∃ q : ℚ, q ∉ C ∧ a < (q:ℝ) ∧ (q:ℝ) < b := by
  induction C using Finset.induction_on generalizing a with
  | empty =>
    obtain ⟨q,hl,hr⟩ := exists_rat_btwn ha
    exact ⟨q,by simp,hl,hr⟩
  | @insert i C _ ih =>
    by_cases hh : (i:ℝ) < b
    · obtain ⟨q,hq,hl,hr⟩ := ih (max_lt ha hh)
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
      exact ⟨q,by simpa [hq] using (Rat.cast_lt.mp h₂).ne',h₁,hr⟩
    obtain ⟨q,hq,hl,hr⟩ := ih ha
    exact ⟨q,by simpa [hq] using (Rat.cast_lt.mp (hr.trans_le (le_of_not_gt hh))).ne,hl,hr⟩

theorem cut_near (p : Parameters) (C : Finset ℚ) (hr : r ∈ unitI) (he : 0 < a) :
    ∃ q : ℚ, q ∉ C ∧ r < rankP p q ∧ rankP p q < r+a := by
  let b := (r+min (1:ℝ) (r+a))/2
  have hh : r < min (1:ℝ) (r+a) := lt_min hr.2 (by linarith)
  have ht : r < b := by unfold b;linarith
  have hl : b < min (1:ℝ) (r+a) := by unfold b;linarith
  have hb : b ∈ unitI := ⟨hr.1.trans ht,(lt_min_iff.mp hl).1⟩
  obtain ⟨x,hx⟩ := (show r ∈ range (rankP p) by rwa [rank_range])
  obtain ⟨y,hy⟩ := (show b ∈ range (rankP p) by rwa [rank_range])
  obtain ⟨q,hq,h1,h2⟩ := avoid C ((rank_strict p).lt_iff_lt.mp (hx.trans_lt (ht.trans_eq hy.symm)))
  exact ⟨q,hq,hx.symm.trans_lt (rank_strict p h1),((rank_strict p h2).trans_eq hy).trans (lt_min_iff.mp hl).2⟩
end Knots

end Wits.Gaussian.V13
