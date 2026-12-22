/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoRoot

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def auxPlant (a : Plant) : Plant :=
  ⟨a.k,prod rt a.s,a.hk,by
    obtain ⟨x,hx,hp⟩ := a.hs
    exact (rt_ok.mul hx).safe_of (by positivity)⟩

theorem aux_valid (h : Matches a p) : Matches (auxPlant a) (aux p) :=
  ⟨h.k,rt_ok.mul h.s⟩

def rank (a : Plant) (q : ℚ) : Raw :=
  plus (lit (1/2)) (cdf (Oracle.div (lit q) a.s a.hs))

theorem prim_eq (x : ℝ) : Resolution.F x = 1/2 + prim x := by
  have hz : prim 0 = 0 := by simp [prim]
  rcases le_total 0 x with h|h
  · have he := (Resolution.probabilities h).trans (prim_diff h).symm
    rw [Resolution.F_zero,hz] at he
    linarith
  have he := (Resolution.probabilities h).trans (prim_diff h).symm
  rw [Resolution.F_zero,hz] at he
  linarith

theorem rank_valid (h : Matches a p) (q : ℚ) :
    Valid (rank a q) (rankP p q) := by
  rw [rankP,prim_eq]
  exact (show Valid (lit (1/2)) ((1:ℝ)/2) by
    simpa using Oracle.const_ok (1/2)).add (((Oracle.const_ok q).quotient h.s a.hs).cdf_ok)

theorem aux_rank_valid (h : Matches a p) (q : ℚ) :
    Valid (rank (auxPlant a) q) (rankP (aux p) q) := rank_valid (aux_valid h) q

end Wits.Gaussian.V13.Knots.Algo
