/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitArithmetic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}

namespace FastN
theorem const (n : ℕ) : FastN X (fun _ => n) := ⟨Fast.const _, Few.const _⟩
theorem lift (h : FastN X n) (I : ι → Finset α) (tag : α → ℚ) :
    FastN (X.push I tag) (n ∘ parent I) :=
  ⟨h.1.lift _ _,h.2.restrict _⟩
theorem add (h : FastN X n) (k : FastN X m) : FastN X (fun i => n i + m i) :=
  ⟨by simpa only [Nat.cast_add] using h.1.add k.1,h.2.plus k.2⟩
theorem mul (h : FastN X n) (k : FastN X m) : FastN X (fun i => n i * m i) :=
  ⟨by simpa only [Nat.cast_mul] using h.1.mul k.1,h.2.mul k.2⟩
theorem pow (h : FastN X n) (k : ℕ) : FastN X (fun i => n i ^ k) :=
  ⟨by simpa only [Nat.cast_pow] using h.1.power k,h.2.pow k⟩
theorem dyadic (h : FastN X n) (hl : Linear X.stage n) :
    FastN X (fun i => 2^n i) := by
  constructor
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Fast.const 2).pow h
  simpa only [Few,Nat.cast_pow,Nat.cast_ofNat] using hl.two
theorem lookup (h : FastN X n) : Fast X (fun i => atIndex (n i)) := by
  obtain ⟨⟨_,h1,h2⟩,hn⟩ := h
  exact ⟨_,Run.rationals h1,((h2.plus hn).plus (Few.const 4)).pow 16⟩
theorem op {k : ℕ → ℕ} (h : FastN X n) (hk : IndexOp k) :
    FastN X (fun i => k (n i)) := by
  obtain ⟨⟨_,h1,h2⟩,hn⟩ := h
  exact ⟨⟨_,Run.index hk h1,(h2.plus hn).plus (Few.const 1)⟩,
    hn.from_le (fun i => by cases hk;exact Nat.sqrt_le_self _;exact Nat.log2_le_self _)⟩
theorem digits (h : FastN X m) (k : FastN X n) (b : Bool) :
    Fast X (fun i => (rank (strand (X.stream i) b (m i)) (n i):ℚ)) := by
  obtain ⟨⟨_,h1,h2⟩,hm⟩ := h
  obtain ⟨⟨_,k1,k2⟩,hn⟩ := k
  exact ⟨_,Run.digits b h1 k1,((((h2.plus k2).plus hm).plus hn).plus (Few.const 4)).pow 6⟩
end FastN
theorem FastZ.lift (h : FastZ X j) (I : ι → Finset α) (tag : α → ℚ) :
    FastZ (X.push I tag) (j ∘ parent I) := Fast.lift h I tag
theorem FastZ.cast (h : FastZ X j) : Fast X (fun i => (j i:ℚ)) := h
theorem FastZ.next (h : FastZ X j) : FastZ X (fun i => j i+1) := by
  simpa only [FastZ,Int.cast_add,Int.cast_one] using h.cast.add (Fast.const 1)

end Wits.Gaussian.BitCost
