/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitEstimates
public import Wits.BitCharge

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

namespace Setup
theorem state_tab_aux (h : Setup X M) (hs : 0 < σ) (k : ℚ) (hn : FastN X n) :
    Tab X (rad X M) n (estimates X M σ k) := by
  let I := gridOf (rad X M) n
  have h0 := h.lift I Int.cast
  exact ⟨h0.est_fast hs (grid_input h.radius hn) k,
    h0.est_e (j := arg I) hs (label_small h.radius.2 hn.2) k⟩

theorem fastMean (h : Setup X M) (hs : 0 < σ) (k : ℚ) :
    Fast X (fun i => signalMean σ (rad X M i) (st X M i)
      (estimates X M σ k i) (Quad.tolerance (X.stage i))) :=
  fast_weighted h.stage h.radius h.states (h.state_tab_aux hs k h.states) (Fast.const 0) (Small.const 0) 8 σ

theorem fast_score (h : Setup X M) (hs : 0 < σ) (k : ℚ) :
    Fast X (fun i => gridScore k σ (X.stage i) (M (X.stage i)) (X.stream i)) :=
  (h.fastMean hs k).add (h.subtotal_aux hs k h.Nfast)
end Setup

end Wits.Gaussian.BitCost
