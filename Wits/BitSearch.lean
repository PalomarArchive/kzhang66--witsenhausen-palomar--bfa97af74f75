/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitTally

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

abbrev pass (k σ : ℚ) (q : ℕ) :=
  passTest (fun _ => limitQ k σ) (initialQ k σ) q

theorem fast_pass (k σ : ℚ) (hq : FastN X q) (hn : FastN X n) (hl : Linear X.stage n) :
    Fast X (fun i => tick (pass k σ (q i) (n i))) := by
  have hm := (FastN.const (initialQ k σ)).mul (hn.dyadic hl)
  have ht := ((Fast.const (1/2)).pow (hq.add (FastN.const 4))).div (Fast.const 100)
  have h1 := ht.branch (fast_limit hm k σ) (Fast.const 0) (Fast.const 1)
  have h2 := (hq.add (FastN.const 1)).1.branch (hm.pow 2).1 h1 (Fast.const 0)
  refine h2.congr (fun i => ?_)
  simp only [tick,pass,passTest,candidate,Machine.delta,Nat.cast_le]
  split
  · rename_i he
    simp only [he,true_and]
    split <;> rename_i ha
    · rw [if_neg (not_lt.mpr ha)]
    · rw [if_pos (lt_of_not_ge ha)]
  · rename_i he
    simp only [he,false_and,if_false]

theorem fast_before (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hn : FastN X n)
    (hl : Linear X.stage n) :
    Fast X (fun i => tick (n i < stopQ k hs (q i))) := by
  have hn' := hn.add (FastN.const 1)
  have h := fast_pass k σ (hq.lift (rangeOf (fun i => n i+1)) Nat.cast)
    (range_input hn') (hl.plus 1).arg
  have hh := fast_range (F := fun i j => tick (pass k σ (q i) j)) hn' h
  refine ((Fast.const 1).branch hh (Fast.const 0) (Fast.const 1)).congr (fun i => ?_)
  simp only [tick_sum]
  by_cases hi : n i < stopQ k hs (q i)
  · have he : ¬∃ j < n i + 1, pass k σ (q i) j := by
      rintro ⟨j,hj,hp⟩
      exact Nat.find_min (termination k hs (q i)) ((Nat.le_of_lt_succ hj).trans_lt hi) hp
    simp only [tick,hi,he,if_true,if_false]
  have he : ∃ j < n i + 1, pass k σ (q i) j :=
    ⟨stopQ k hs (q i),Nat.lt_succ_of_le (le_of_not_gt hi),Nat.find_spec (termination k hs (q i))⟩
  simp only [tick,hi,he,if_true,if_false]

end Wits.Gaussian.BitCost
