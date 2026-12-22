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

abbrev rows (X : Env ι) (M : ℕ → ℕ) (σ k : ℚ) := fun i =>
  action k (X.stage i) (rad X M i) (os X M σ i) (st X M i) (values X M σ i)
abbrev estimates (X : Env ι) (M : ℕ → ℕ) (σ k : ℚ) := fun i =>
  estimate k (X.stage i) (rad X M i) (os X M σ i) (st X M i) (values X M σ i)

namespace Setup
theorem fastRow (h : Setup X M) (hs : 0 < σ) (hx : Fast X f)
    (hu : Fast X u) (hu' : Small X.stage u) (k : ℚ) :
    Fast X (fun i => rowPrice k (rad X M i) (os X M σ i) (values X M σ i)
      (f i) (u i) (Quad.tolerance (X.stage i))) :=
  ((Fast.const (k^2)).mul ((hu.sub hx).power 2)).add
    (fast_risk h.stage h.radius (h.obs hs) (h.receiver hs) hu hu')

theorem action_fast (h : Setup X M) (hs : 0 < σ) (hj : FastZ X j) (k : ℚ) :
    Fast X (fun i => rows X M σ k i (j i)) := by
  let I := possible (rad X M) (st X M)
  have hx := (Fast.mid hj h.states).div (Fast.const 8)
  have hc := (h.lift I id).fastRow hs (hx.lift I id) (choice_input h.radius h.states)
    (choice_bound h.radius h.states) k
  exact fast_min (F := fun i => costs k (X.stage i) (rad X M i) (os X M σ i) (st X M i)
    (values X M σ i) (j i)) h.radius h.states hc

theorem action_small (h : Setup X M) (σ k : ℚ) (j : ι → ℤ) :
    Small X.stage (fun i => rows X M σ k i (j i)) := by
  apply (h.radius.2.small.div 2).bound
  intro i
  have hh := nodes_bound (chooseSignal_ok (rad X M i) (st X M i)
    (costs k (X.stage i) (rad X M i) (os X M σ i) (st X M i) (values X M σ i) (j i))).1
  rw [le_div_iff₀ (by norm_num)] at hh ⊢
  exact_mod_cast hh

theorem est_fast (h : Setup X M) (hs : 0 < σ) (hj : FastZ X j) (k : ℚ) :
    Fast X (fun i => estimates X M σ k i (j i)) :=
  h.fastRow hs ((Fast.mid hj h.states).div (Fast.const 8))
    (h.action_fast hs hj k) (h.action_small σ k j) k
end Setup

end Wits.Gaussian.BitCost
