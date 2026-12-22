/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitRadius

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

theorem padded_lt (N : ℕ → ℕ) (n q : ℕ) :
    n < padSizes N q ↔ n < q+1 ∨ ∃ j < q+1, n+j < N j+q := by
  induction q generalizing n with
  | zero =>
    rw [padSizes,lt_max_iff]
    simp [or_comm]
  | succ q ih =>
    rw [padSizes,lt_max_iff]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_lt_succ_iff,ih,Nat.succ_lt_succ_iff]
      constructor
      · rintro (ha|hb|⟨j,hj,he⟩)
        · exact Or.inr ⟨q+1,by omega,by omega⟩
        · exact Or.inl hb
        · exact Or.inr ⟨j,by omega,by omega⟩
      rintro (ha|⟨j,hj,he⟩)
      · exact Or.inr (Or.inl ha)
      by_cases ht : j = q+1
      · subst j;left;omega
      exact Or.inr (Or.inr ⟨j,by omega,by omega⟩)

theorem FastN.less (hm : FastN X m) (hn : FastN X n) :
    Fast X (fun i => tick (m i < n i)) := by
  refine (hn.1.branch hm.1 (Fast.const 0) (Fast.const 1)).congr fun i => ?_
  simp only [tick,Nat.cast_le]
  split <;> rename_i he
  · simp [not_lt.mpr he]
  · simp [lt_of_not_ge he]

theorem fast_padded_test (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hl : Linear X.stage q)
    (hn : FastN X n) :
    Fast X (fun i => tick (n i < sizeQ k hs (q i))) := by
  let N := fun i => 100*cutoffQ k hs i^2
  let I := rangeOf (fun i => q i+1)
  have hq' := hq.add (FastN.const 1)
  have hj := range_input hq'
  have hc := fast_radius k hs hj (hl.plus 1).arg
  have hN := (FastN.const 100).mul (hc.pow 2)
  have hh := ((hn.lift I Nat.cast).add hj).less (hN.add (hq.lift I Nat.cast))
  have ht := fast_range (F := fun i j => tick (n i+j < N j+q i)) hq' hh
  have he := hq'.1.branch hn.1 ((Fast.const 1).branch ht (Fast.const 1) (Fast.const 0))
    (Fast.const 1)
  refine he.congr fun i => ?_
  change _ = tick (n i < padSizes N (q i))
  simp only [tick_sum]
  simp only [tick,Nat.cast_le,padded_lt]
  by_cases hi : q i+1 ≤ n i
  · simp [hi,not_lt.mpr hi,Finset.Nonempty]
  simp [hi,lt_of_not_ge hi]

theorem fast_padded (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hl : Linear X.stage q) :
    FastN X (fun i => sizeQ k hs (q i)) := by
  obtain ⟨C,hC⟩ := cutoff_linear k hs
  let D := 100*C+1
  have hb (i) : 100*(cutoffQ k hs i)^2 ≤ D*(i+1) :=
    (cap_n hC 100 i).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hn := (FastN.const D).mul (hq.add (FastN.const 1))
  let I := rangeOf (fun i => D*(q i+1))
  refine Fast.tally hn (fun i => pad_linear (by unfold D;omega) hb (q i)) ?_
  exact fast_padded_test k hs (hq.lift I Nat.cast) (hl.restrict (parent I)) (range_input hn)

end Wits.Gaussian.BitCost
