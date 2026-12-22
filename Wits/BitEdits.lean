/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitEntry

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

theorem fast_selected (hm : FastN X m) (hN : FastN X N) (hn : FastN X n) (hf : Fast X f) :
    Fast X (fun i => if selected (m i) (N i) (n i) then f i else 0) := by
  have h := hN.1.branch hn.1 (Fast.const 0)
    (hn.lookup.abs.branch (hm.1.div (Fast.const 8)) hf (Fast.const 0))
  refine h.congr fun i => ?_
  by_cases hi : N i ≤ n i
  · simp [selected,hi,not_lt.mpr hi]
  simp [selected,hi,lt_of_not_ge hi]

theorem Fast.roundedQ (hf : Fast X f) (hn : FastN X n) :
    Fast X (fun i => rounded (n i) (f i)) :=
  let d := hn.1.add (Fast.const 1)
  (hf.mul d).floor.cast.div d

theorem Small.roundedQ (hf : Small q f) (hn : Few q n) :
    Small q (fun i => rounded (n i) (f i)) := by
  apply Small.step (n := n)
  apply ((hf.mul (hn.small.add (Small.const 1))).abs.add (Small.const 1)).bound
  intro i
  let x := f i * (n i+1)
  change |(⌊x⌋:ℚ)| ≤ |x|+1
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,le_abs_self x,neg_le_abs x]

theorem fast_weight (hn : FastN X n) : Fast X (fun i => weightQ (n i)) :=
  (Fast.const (1/2)).pow ((hn.add (FastN.const 1)).add
    ((hn.lookup.power 2).ceil ((lookup_small hn.2).pow 2)))

theorem Setup.edits (h : Setup X M) (hn : FastN X n) (k σ : ℚ) :
    let e := fun i => updateValue k σ (rad X M i) (sz X M i) (st X M i) (X.stream i) (n i)
    Fast X e ∧ Small X.stage e := by
  have ha := ((Fast.const 2).mul hn.lookup.abs).add (Fast.const ((2+2*(σ+1))/k))
  have hb := ((Small.const 2).mul (lookup_small hn.2).abs).add (Small.const ((2+2*(σ+1))/k))
  have he := (hb.mul (small_digit (X := X) h.linearN n true)).roundedQ h.states.2
  refine ⟨fast_selected h.radius h.Nfast hn
    ((ha.mul (fast_digit h.Nfast hn true)).roundedQ h.states),?_⟩
  apply he.abs.bound
  intro i
  unfold updateValue
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

end Wits.Gaussian.BitCost
