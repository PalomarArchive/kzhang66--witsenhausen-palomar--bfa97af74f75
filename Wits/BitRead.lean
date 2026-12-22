/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitEdits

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

theorem Fast.chooseEq {l r : ι → ℚ} (hf : Fast X f) (hg : Fast X g) (hl : Fast X l) (hr : Fast X r) :
    Fast X (fun i => if f i = g i then l i else r i) := by
  refine (hf.branch hg (hg.branch hf hl hr) hr).congr fun i => ?_
  rcases lt_trichotomy (f i) (g i) with h | h | h
  · simp [h.le,h.ne,not_le.mpr h]
  · simp [h]
  · simp [h.le,h.ne',not_le.mpr h]

theorem FastZ.cell (hm : FastN X m) (hn : FastN X n) (hf : Fast X f) :
    FastZ X (fun i => if f i = m i then edge (m i) (n i)-1 else ⌊f i*((n i:ℚ)+1)⌋) := by
  have h1 := hn.1.add (Fast.const 1)
  have h2 := (hm.1.mul h1).sub (Fast.const 1)
  have h3 := (hf.mul h1).floor.cast
  refine (hf.chooseEq hm.1 h2 h3).congr fun i => ?_
  by_cases hi : f i = m i <;> simp [edge,hi]

theorem fast_read (hm : FastN X m) (hn : FastN X n) (hf : Fast X f)
    (hv : ∀ j : ι → ℤ, FastZ X j → Fast X (fun i => v i (j i))) :
    Fast X (fun i => rationalRead (m i) (n i) (v i) (f i)) :=
  hf.abs.branch hm.1 (hv _ (FastZ.cell hm hn hf)) (Fast.const 0)

end Wits.Gaussian.BitCost
