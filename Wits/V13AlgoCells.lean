/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoBounds

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Quad Grid Cutoff

def box (n : ℕ) (j : ℤ) := Band.mk (wall 1 0 n j) (wall 1 0 n (j+1))

noncomputable def cellBox (x : ℝ) (n : ℕ) := box n (label n x)

theorem box_in (x : ℝ) (n : ℕ) :
    ((cellBox x n).lo:ℝ) ≤ x ∧ x ≤ ((cellBox x n).hi:ℝ) := by
  have h : x ∈ slot 1 0 n (label n x) := by
    rw [slot_iff (by norm_num : (0:ℚ)<1)]
    simp
  exact ⟨h.1,h.2.le⟩

theorem box_width (x : ℝ) (n : ℕ) :
    ((cellBox x n).hi:ℝ)-((cellBox x n).lo:ℝ) = (step n:ℝ) := by
  simp only [cellBox,box,wall,step]
  push_cast
  ring

theorem box_tracks (x : ℝ) : Tracks (cellBox x) x := by
  have hl := (tendsto_const_nhds (x := x)).sub step_zero
  have hu := (tendsto_const_nhds (x := x)).add step_zero
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine ⟨fun i => (box_in x i).1,fun i => (box_in x i).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ (fun i => (box_in x i).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun i => (box_in x i).2) ?_⟩
  · intro i;dsimp only;linarith only [box_width x i,(box_in x i).2]
  intro i;dsimp only;linarith only [box_width x i,(box_in x i).1]

theorem cells_eventually (x : ℝ) : ∀ᶠ n in atTop, label n x ∈ labels n n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with n hn
  apply (cell_test n n x).mpr
  exact ⟨(abs_lt.mp hn).1.le,(abs_lt.mp hn).2⟩

end Wits.Gaussian.V13.Knots.Algo
