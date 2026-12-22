/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitInteger
public import Wits.BitSound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}

abbrev rangeOf (n : ι → ℕ) := fun i => Finset.range (n i)
abbrev gridOf (m n : ι → ℕ) := fun i => labels (m i) (n i)
abbrev possible (m n : ι → ℕ) := fun i => signals (m i) (n i)
abbrev Env.range (X : Env ι) (n : ι → ℕ) := X.push (rangeOf n) Nat.cast
abbrev Env.grid (X : Env ι) (m n : ι → ℕ) := X.push (gridOf m n) Int.cast
abbrev Env.choices (X : Env ι) (m n : ι → ℕ) := X.push (possible m n) id

theorem uniform {tag : α → ℚ} {v : Inside I → ℚ}
    (h : Fast (X.push I tag) v) :
    ∃ w, Few X.stage w ∧ Run (X.push I tag) v (w ∘ parent I) := by
  obtain ⟨r,hr,hc⟩ := h
  obtain ⟨C,hC⟩ := Few.iff.mp hc
  exact ⟨fun i => 2^(C*(X.stage i+1)),Few.iff.mpr ⟨C,fun _ => le_rfl⟩,hr.widen hC⟩

theorem fast_range {F : ι → ℕ → ℚ} (hn : FastN X n)
    (hf : Fast (X.range n) (fun z => F z.1.1 z.1.2)) :
    Fast X (fun i => ∑ j ∈ Finset.range (n i), F i j) := by
  obtain ⟨w,hw,hr⟩ := uniform hf
  obtain ⟨⟨u,hu,hu'⟩,hn⟩ := hn
  exact ⟨_,Run.range (F := F) hu hr,
    (((hn.plus (Few.const 1)).mul (hw.plus (Few.const 1))).plus hu').plus (Few.const 1)⟩

theorem fast_grid {F : ι → ℤ → ℚ} (hm : FastN X m) (hn : FastN X n)
    (hf : Fast (X.grid m n) (fun z => F z.1.1 z.1.2)) :
    Fast X (fun i => ∑ j ∈ labels (m i) (n i), F i j) := by
  obtain ⟨w,hw,hr⟩ := uniform hf
  obtain ⟨⟨u,hu,hu'⟩,hm⟩ := hm
  obtain ⟨⟨v,hv,hv'⟩,hn⟩ := hn
  have hc := ((Few.const 2).mul hm).mul (hn.plus (Few.const 1))
  exact ⟨_,Run.grid (F := F) hu hv hr,
    (hc.plus (Few.const 2)).mul (((hw.plus hu').plus hv').plus (Few.const 3))⟩

theorem fast_min {F : ι → ℚ → ℚ} (hm : FastN X m) (hn : FastN X n)
    (hf : Fast (X.choices m n) (fun z => F z.1.1 z.1.2)) :
    Fast X (fun i => chooseSignal (m i) (n i) (F i)) := by
  obtain ⟨w,hw,hr⟩ := uniform hf
  obtain ⟨⟨u,hu,hu'⟩,hm⟩ := hm
  obtain ⟨⟨v,hv,hv'⟩,hn⟩ := hn
  have hc := ((Few.const 2).mul hm).mul (hn.plus (Few.const 1))
  exact ⟨_,Run.minimize (F := F) hu hv hr,
    ((hc.plus hn).plus (Few.const 3)).mul (((hw.plus hu').plus hv').plus (Few.const 8))⟩

end Wits.Gaussian.BitCost
