/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoExpense

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

variable {L : ℕ → Band} {x : ℝ}

def shrinks (L : ℕ → Band) : Prop := ∀ δ : ℚ, 0 < δ → ∃ n, (L n).hi - (L n).lo < δ

theorem Tracks.shrinks (h : Tracks L x) : Algo.shrinks L := by
  intro δ hd
  have ht := h.high.sub h.low
  rw [sub_self] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < δ by exact_mod_cast hd))).exists
  change ((L n).hi:ℝ) - (L n).lo < δ at hn
  exact ⟨n,by exact_mod_cast hn⟩

def squeezeBand (L : ℕ → Band) (h : shrinks L) : Raw := fun δ =>
  if hd : 0 < δ then (L (Nat.find (h δ hd))).lo else 0

theorem squeezeBand_ok (h : Tracks L x) (hs : shrinks L) : Valid (squeezeBand L hs) x := by
  constructor
  intro δ hd
  let n := Nat.find (hs δ hd)
  have hh : ((L n).hi:ℝ) - (L n).lo < δ := by exact_mod_cast Nat.find_spec (hs δ hd)
  rw [squeezeBand,dif_pos hd]
  change |((L n).lo:ℝ) - x| ≤ δ
  rw [abs_of_nonpos (sub_nonpos.mpr (h.left n))]
  linarith only [hh,h.right n]

def meter (a : Plant) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool) (d : Formula) : Raw :=
  squeezeBand (charge a q C j d) (by
    obtain ⟨p,h⟩ := represents a
    exact (charge_tracks h q C j d).shrinks)

theorem meter_ok (h : Matches a p) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool) (d : Formula) :
    Valid (meter a q C j d) (expense p ((output h).U q) (region C j) d) :=
  squeezeBand_ok (charge_tracks h q C j d) _

end Wits.Gaussian.V13.Knots.Algo
