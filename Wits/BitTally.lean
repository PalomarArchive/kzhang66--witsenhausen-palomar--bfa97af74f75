/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}
variable {l N : ι → ℕ} {v : ι → ℤ → ℚ} {u : ι → ℚ}
variable {M : ℕ → ℕ}

theorem Linear.from_le (h : Linear q n) (hle : ∀ i, m i ≤ n i) : Linear q m := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D,fun i => (hle i).trans (hD i)⟩

theorem Linear.scale (h : Linear q n) (D : ℕ) : Linear q (fun i => D*n i) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨D*C,fun i => by rw [mul_assoc];exact Nat.mul_le_mul_left D (hC i)⟩

theorem Linear.arg (h : Linear X.stage n) :
    Linear (X.range n).stage (BitCost.arg (rangeOf n)) :=
  (h.restrict (parent (rangeOf n))).from_le (fun z => (Finset.mem_range.mp z.2).le)

def tick (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem tick_sum (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    1 ≤ ∑ j ∈ Finset.range n, tick (P j) ↔ ∃ j < n, P j := by
  simp only [tick,Finset.sum_boole]
  rw [Nat.one_le_cast,Finset.one_le_card]
  simp [Finset.Nonempty]

theorem tally {s n : ℕ} (hs : s ≤ n) :
    (∑ j ∈ Finset.range n, tick (j < s)) = (s:ℚ) := by
  have he : (Finset.range n).filter (· < s) = Finset.range s := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le hs)
  simp only [tick,Finset.sum_boole,he,Finset.card_range]

theorem Fast.tally {s n : ι → ℕ} (hn : FastN X n) (hs : ∀ i, s i ≤ n i)
    (hf : Fast (X.range n) (fun z => tick (z.1.2 < s z.1.1))) :
    FastN X s :=
  ⟨(fast_range (F := fun i j => tick (j < s i)) hn hf).congr
    (fun i => BitCost.tally (hs i)),hn.2.from_le hs⟩

end Wits.Gaussian.BitCost
