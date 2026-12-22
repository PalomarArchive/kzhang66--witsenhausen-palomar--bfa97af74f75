/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoFloor
public import Wits.V13AlgoIntegrate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Quad Grid Cutoff
def channelTable (a : Plant) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) : Table := fun n i => channel a q C j d n (box n i.1) (box n i.2)

def residualTable (a : Plant) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) : Table := fun n i =>
  (majorBand a d (box n i.1) (box n i.2)).diff (channelTable a q C j d n i)

def charge (a : Plant) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool) (d : Formula)
    (n : ℕ) : Band :=
  ⟨lowTable a (channelTable a q C j d) n,
    readHigh (totalBound a d) n - lowTable a (residualTable a q C j d) n⟩

theorem charge_tracks (h : Matches a p) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool)
    (d : Formula) :
    Tracks (charge a q C j d) (expense p ((output h).U q) (region C j) d) := by
  rw [←gated_integral h]
  have hi := gated_integrable h q C j d
  have hm := (bound_integrable a p d).1
  have ht := channel_tracks h q C j d
  have hl := table_limit (H := channelTable a q C j d) h hi (gated_nn _ _ _ _ _) ht
  have hh := table_limit (H := residualTable a q C j d) h (hm.sub hi)
    (fun t => sub_nonneg.mpr (gated_upper h q C j d t))
    (ht.mono (fun t h' => (major_tracks a d t.1 t.2).diff h'))
  have he := tracks_raw (totalBound_valid h d)
  simp only [Pi.sub_apply,integral_sub hm hi] at hh
  refine ⟨hl.1,?_,hl.2,?_⟩
  · intro n
    simp only [charge,Rat.cast_sub]
    exact le_sub_comm.mpr ((hh.1 n).trans (sub_le_sub_right (he.right n) _))
  simp only [charge,Rat.cast_sub]
  have hh' := he.high.sub hh.2
  rw [sub_sub_cancel] at hh'
  exact hh'

end Wits.Gaussian.V13.Knots.Algo
