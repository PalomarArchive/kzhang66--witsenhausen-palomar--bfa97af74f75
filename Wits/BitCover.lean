/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitRadius
public import Wits.ComputedCover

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

theorem fast_coverQ (k σ : ℚ) (hm : FastN X m) :
    Fast X (fun i => coverQ k σ (m i)) := by
  have z := Fast.const (X := X)
  have a := hm.1
  have he := ((z 1).add ((z 2).mul ((a.add (z (2*σ))).power 4))).mul a
  have hf := ((z σ⁻¹).mul ((z 2).mul a)).add (z (1/(2*k^2)))
  exact ((he.mul hf).add (z 8)).add (z (2*outsideQ k σ))

theorem fast_test (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hn : FastN X n) (hl : Linear X.stage n) :
    Fast X (fun i => tick (actionTest k hs (q i) (n i))) := by
  have hm := fast_radius k hs ((FastN.const 6).mul hn) (hl.scale 6)
  have ht := (Fast.const 2).pow hn
  have h1 := ht.branch (fast_coverQ k σ hm) (Fast.const 0) (Fast.const 1)
  refine (hq.1.branch hn.1 h1 (Fast.const 0)).congr (fun i => ?_)
  simp only [tick,actionTest,Nat.cast_le]
  split
  · rename_i he
    simp only [he,true_and]
    split <;> rename_i ha
    · rw [if_neg (not_lt.mpr ha)]
    · rw [if_pos (lt_of_not_ge ha)]
  · rename_i he
    simp only [he,false_and,if_false]

theorem fast_before_hit (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hn : FastN X n)
    (hl : Linear X.stage n) :
    Fast X (fun i => tick (n i < hit k hs (q i))) := by
  have hn' := hn.add (FastN.const 1)
  have h := fast_test k hs (hq.lift (rangeOf (fun i => n i+1)) Nat.cast)
    (range_input hn') (hl.plus 1).arg
  have hh := fast_range (F := fun i j => tick (actionTest k hs (q i) j)) hn' h
  refine ((Fast.const 1).branch hh (Fast.const 0) (Fast.const 1)).congr (fun i => ?_)
  simp only [tick_sum]
  by_cases hi : n i < hit k hs (q i)
  · have he : ¬∃ j < n i + 1, actionTest k hs (q i) j := by
      rintro ⟨j,hj,hp⟩
      exact Nat.find_min (test_exists k hs (q i)) ((Nat.le_of_lt_succ hj).trans_lt hi) hp
    simp only [tick,hi,he,if_true,if_false]
  have he : ∃ j < n i + 1, actionTest k hs (q i) j :=
    ⟨hit k hs (q i),Nat.lt_succ_of_le (le_of_not_gt hi),Nat.find_spec (test_exists k hs (q i))⟩
  simp only [tick,hi,he,if_true,if_false]


theorem fast_hit (k : ℚ) (hs : 0 < σ) (hq : FastN X X.stage) :
    FastN X (fun i => hit k hs (X.stage i)) := by
  obtain ⟨B,hB⟩ := large_budget k hs
  have hn := hq.add (FastN.const B)
  have hlin := (at_stage X.stage).plus B
  refine Fast.tally hn (fun i => ?_) ?_
  · exact Nat.find_min' (test_exists k hs (X.stage i)) ⟨Nat.le_add_right _ _,hB _ (by omega)⟩
  exact fast_before_hit k hs (hq.lift _ Nat.cast) (range_input hn) hlin.arg

theorem fast_coverIndex (k : ℚ) (hs : 0 < σ) (hq : FastN X X.stage) :
    FastN X (coverIndex k hs ∘ X.stage) :=
  (FastN.const 6).mul (fast_hit k hs hq)

end Wits.Gaussian.BitCost
