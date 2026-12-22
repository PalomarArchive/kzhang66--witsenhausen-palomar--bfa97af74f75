/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoMask
public import Wits.V13AlgoMajor

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Quad Grid Cutoff

noncomputable def gated (p : Parameters) (A : ℝ → ℝ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) (t : ℝ × ℝ) :=
  (region C j).indicator (fun x => actualPair p A d x t.2) t.1

def channel (a : Plant) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool) (d : Formula)
    (n : ℕ) (X Z : Band) :=
  mask C j X (pairPrice a q d n X Z)

theorem away (p : Parameters) (C : Finset ℚ) :
    ∀ᵐ t ∂p.source.prod noise, ∀ i : ↥C, t.1 ≠ (i.val:ℝ) := by
  have hx : ∀ᵐ x ∂p.source, ∀ i : ↥C, x ≠ (i.val:ℝ) := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simp
  exact Measure.quasiMeasurePreserving_fst.ae hx

theorem gated_nn (p : Parameters) (A : ℝ → ℝ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) (t : ℝ × ℝ) : 0 ≤ gated p A C j d t := by
  unfold gated
  by_cases h : t.1 ∈ region C j
  · rw [indicator_of_mem h]
    unfold actualPair
    positivity
  rw [indicator_of_notMem h]

theorem gated_upper (h : Matches a p) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) (t : ℝ × ℝ) :
    gated p ((output h).U q) C j d t ≤ boundPair a d t.1 t.2 := by
  apply le_trans _ (pair_bound h q d t.1 t.2)
  unfold gated
  by_cases ht : t.1 ∈ region C j
  · rw [indicator_of_mem ht]
  rw [indicator_of_notMem ht]
  unfold actualPair
  positivity

theorem channel_tracks (h : Matches a p) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) :
    ∀ᵐ t ∂p.source.prod noise,
      Tracks (fun n => channel a q C j d n (cellBox t.1 n) (cellBox t.2 n))
        (gated p ((output h).U q) C j d t) := by
  filter_upwards [away p C] with t ht
  have hn : 0 ≤ actualPair p ((output h).U q) d t.1 t.2 := by unfold actualPair;positivity
  change Tracks _ ((region C j).indicator (fun x => actualPair p ((output h).U q) d x t.2) t.1)
  have he : (region C j).indicator (fun x => actualPair p ((output h).U q) d x t.2) t.1 =
      (region C j).indicator (fun _ => actualPair p ((output h).U q) d t.1 t.2) t.1 := by
    by_cases hr : t.1 ∈ region C j <;> simp [hr]
  rw [he]
  exact tracks_mask C j ht (pair_tracks h q d t.1 t.2) hn

end Wits.Gaussian.V13.Knots.Algo
