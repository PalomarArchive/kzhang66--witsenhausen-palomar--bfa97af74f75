/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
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

theorem row_bound (hm : Few q m) (hn : Few q n)
    (hv : Small (q ∘ parent (gridOf m n)) (fun z => v z.1.1 z.1.2))
    (hx : Small q f) (hu : Small q u) (k : ℚ) :
    Small q (fun i => rowPrice k (m i) (n i) (v i) (f i) (u i) (tolerance (q i))) :=
  ((Small.const (k^2)).mul ((hu.sub hx).pow 2)).add (risk_small (v := v) hm hn hv hu)

theorem mid_small (hj : Small q (fun i => (j i:ℚ))) (n : ι → ℕ) :
    Small q (fun i => center (n i) (j i)) :=
  (((hj.add (Small.const (1/2))).step n).div 8)

theorem Setup.est_e (h : Setup X M) (hs : 0 < σ)
    (hj : Small X.stage (fun i => (j i:ℚ))) (k : ℚ) :
    Small X.stage (fun i => estimates X M σ k i (j i)) := by
  have ht := row_bound (v := values X M σ) (q := X.stage) (m := rad X M) (n := os X M σ)
    h.radius.2 (h.obs hs).2 (h.receiver hs).2 (mid_small hj (st X M)) (h.action_small σ k j) k
  simpa only [estimates,estimate,costs,rows] using ht

end Wits.Gaussian.BitCost
