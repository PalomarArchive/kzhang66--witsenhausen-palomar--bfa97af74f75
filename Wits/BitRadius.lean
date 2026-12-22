/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitSearch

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

theorem cutoff_linear (k : ℚ) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ q, (cutoffQ k hs q)^2 ≤ C*(q+1) := by
  obtain ⟨L,hL⟩ := stopQ_exists k hs
  refine ⟨(initialQ k σ)^2+4*L,fun i => ?_⟩
  obtain ⟨j,hj,_,hl⟩ := hL i
  have hi : stopQ k hs i ≤ j := Nat.find_min' (termination k hs i) hj
  apply le_trans _ hl
  unfold cutoffQ candidate
  gcongr

theorem stop_linear_aux (k : ℚ) (hs : 0 < σ) (hl : Linear X.stage q) :
    Linear X.stage (fun i => stopQ k hs (q i)) := by
  obtain ⟨C,hC⟩ := cutoff_linear k hs
  apply ((hl.plus 1).scale C).from_le
  intro i
  have hi := hC (q i)
  let j := stopQ k hs (q i)
  have ht : j < cutoffQ k hs (q i) :=
    (Nat.lt_two_pow_self : j < 2^j).trans_le
      (Nat.le_mul_of_pos_left _ (by unfold initialQ;positivity))
  exact ht.le.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hi)

theorem fast_stop (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hl : Linear X.stage q) :
    FastN X (fun i => stopQ k hs (q i)) := by
  obtain ⟨C,hC⟩ := cutoff_linear k hs
  let n := fun i => C*(q i+1)
  have hn : FastN X n := (FastN.const C).mul (hq.add (FastN.const 1))
  have hlin : Linear X.stage n := (hl.plus 1).scale C
  refine Fast.tally hn (fun i => ?_) ?_
  · let j := stopQ k hs (q i)
    have ht : j < cutoffQ k hs (q i) :=
      (Nat.lt_two_pow_self : j < 2^j).trans_le
        (Nat.le_mul_of_pos_left _ (by unfold initialQ;positivity))
    exact ht.le.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hC (q i)))
  exact fast_before k hs (hq.lift (rangeOf n) Nat.cast) (range_input hn) hlin.arg

theorem fast_radius (k : ℚ) (hs : 0 < σ) (hq : FastN X q) (hl : Linear X.stage q) :
    FastN X (fun i => cutoffQ k hs (q i)) :=
  (FastN.const (initialQ k σ)).mul ((fast_stop k hs hq hl).dyadic (stop_linear_aux k hs hl))

theorem setup_actual (k : ℚ) (hs : 0 < σ) (hq : FastN X X.stage) :
    Setup X (cutoffQ k hs) :=
  ⟨hq,fast_radius k hs hq (at_stage X.stage),cutoff_linear k hs⟩

end Wits.Gaussian.BitCost
