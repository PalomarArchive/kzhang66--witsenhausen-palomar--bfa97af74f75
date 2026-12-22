/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitRead
public import Wits.BitRows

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

abbrev charge (X : Env ι) (M : ℕ → ℕ) (σ k : ℚ) := fun i =>
  chargeQ k σ (X.stage i) (rad X M i) (os X M σ i) (st X M i) (sz X M i)
    (values X M σ i) (X.stream i)

namespace Setup
theorem charge_fast (h : Setup X M) (hs : 0 < σ) (k : ℚ) (hn : FastN X n) :
    Fast X (fun i => charge X M σ k i (n i)) := by
  obtain ⟨he,he'⟩ := h.edits hn k σ
  have h1 := h.fastRow hs hn.lookup he he' k
  have h2 := fast_read (v := estimates X M σ k) h.radius h.states
    ((Fast.const 8).mul hn.lookup) (fun _ hj => h.est_fast hs hj k)
  exact fast_selected h.radius h.Nfast hn (((Fast.const 1).min (h1.sub h2)).max (Fast.const 0))

theorem subtotal_aux (h : Setup X M) (hs : 0 < σ) (k : ℚ) (hn : FastN X n) :
    Fast X (fun i => ∑ j ∈ Finset.range (n i), weightQ j * charge X M σ k i j) := by
  let I := rangeOf n
  have hj := range_input hn
  have hf := (h.lift I Nat.cast).charge_fast hs k hj
  exact fast_range (F := fun i j => weightQ j * charge X M σ k i j) hn ((fast_weight hj).mul hf)
end Setup

end Wits.Gaussian.BitCost
