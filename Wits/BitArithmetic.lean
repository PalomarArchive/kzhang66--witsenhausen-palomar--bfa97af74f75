/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitLanguage

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}

namespace Fast
theorem congr (h : Fast X f) (he : ∀ i, f i = g i) : Fast X g := (funext he : f = g) ▸ h
theorem const (c : ℚ) : Fast X (fun _ => c) := ⟨_,Run.literal X c,Few.const _⟩
theorem read (h : X.input f) (hf : ∀ i, Fits (f i) (n i)) (hn : Few X.stage n) : Fast X f :=
  ⟨_,Run.read h hf,hn.plus (Few.const _)⟩
theorem lift (h : Fast X f) (I : ι → Finset α) (tag : α → ℚ) :
    Fast (X.push I tag) (f ∘ parent I) := by
  obtain ⟨_,h1,h2⟩ := h
  exact ⟨_,h1.lift I tag,h2.restrict _⟩
theorem unary {op : ℚ → ℚ} (h : Fast X f) (k : Unary op) :
    Fast X (fun i => op (f i)) := by
  obtain ⟨_,h1,h2⟩ := h
  exact ⟨_,Run.unary k h1,h2.plus (Few.const _)⟩
theorem binary {op : ℚ → ℚ → ℚ} (h : Fast X f) (k : Fast X g) (hh : Binary op) :
    Fast X (fun i => op (f i) (g i)) := by
  obtain ⟨_,h1,h2⟩ := h
  obtain ⟨_,k1,k2⟩ := k
  exact ⟨_,Run.binary hh h1 k1,(h2.plus k2).plus (Few.const _)⟩
theorem add (h : Fast X f) (k : Fast X g) : Fast X (fun i => f i+g i) := h.binary k .add
theorem sub (h : Fast X f) (k : Fast X g) : Fast X (fun i => f i-g i) := h.binary k .sub
theorem mul (h : Fast X f) (k : Fast X g) : Fast X (fun i => f i*g i) := h.binary k .mul
theorem div (h : Fast X f) (k : Fast X g) : Fast X (fun i => f i/g i) := h.binary k .div
theorem min (h : Fast X f) (k : Fast X g) : Fast X (fun i => Min.min (f i) (g i)) := h.binary k .lo
theorem max (h : Fast X f) (k : Fast X g) : Fast X (fun i => Max.max (f i) (g i)) := h.binary k .hi
theorem abs (h : Fast X f) : Fast X (fun i => |f i|) := h.unary .abs
theorem neg (h : Fast X f) : Fast X (fun i => -f i) := h.unary .neg
theorem inv (h : Fast X f) : Fast X (fun i => (f i)⁻¹) := h.unary .inv
theorem floor (h : Fast X f) : FastZ X (fun i => ⌊f i⌋) := h.unary .floor
theorem ceil (h : Fast X f) (hf : Small X.stage f) : FastN X (fun i => ⌈f i⌉₊) :=
  ⟨h.unary .ceil,hf.ceil⟩
theorem branch {l r : ι → ℚ} (h : Fast X f) (k : Fast X g) (hl : Fast X l) (hr : Fast X r) :
    Fast X (fun i => if f i ≤ g i then l i else r i) := by
  obtain ⟨_,h1,h2⟩ := h
  obtain ⟨_,k1,k2⟩ := k
  obtain ⟨_,l1,l2⟩ := hl
  obtain ⟨_,r1,r2⟩ := hr
  exact ⟨_,Run.branch h1 k1 l1 r1,(((h2.plus k2).plus l2).plus r2).plus (Few.const _)⟩
theorem pow (h : Fast X f) (hn : FastN X n) : Fast X (fun i => f i ^ n i) := by
  obtain ⟨_,h1,h2⟩ := h
  obtain ⟨⟨_,k1,k2⟩,h3⟩ := hn
  exact ⟨_,Run.power h1 k1,(((h2.plus (Few.const 1)).mul (h3.plus (Few.const 1))).plus k2).plus (Few.const 1)⟩
theorem power (h : Fast X f) (k : ℕ) : Fast X (fun i => f i ^ k) :=
  h.pow (n := fun _ => k) ⟨const _,Few.const _⟩
end Fast

end Wits.Gaussian.BitCost
