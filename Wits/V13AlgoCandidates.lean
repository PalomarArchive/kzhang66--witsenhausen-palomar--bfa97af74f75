/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoRank

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def ratAt (n : ℕ) : ℚ :=
  let x := ((Encodable.decode (α := ℤ × ℕ) n).getD (0,1))
  (x.1:ℚ)/(x.2:ℚ)

theorem ratAt_onto (q : ℚ) : ∃ k, ratAt k = q := by
  refine ⟨Encodable.encode (q.num,q.den),?_⟩
  rw [ratAt,Encodable.encodek]
  exact Rat.num_div_den q

def pairAt (n : ℕ) : ℚ × ℚ :=
  (ratAt (Nat.unpair n).1, ratAt (Nat.unpair n).2)

theorem pairAt_onto (q r : ℚ) : ∃ k, pairAt k = (q,r) := by
  obtain ⟨j,hj⟩ := ratAt_onto q
  obtain ⟨k,hk⟩ := ratAt_onto r
  exact ⟨Nat.pair j k,by simp [pairAt,hj,hk]⟩

theorem represents (a : Plant) : ∃ p, Matches a p := by
  obtain ⟨k,hk,hk'⟩ := a.hk
  obtain ⟨s,hs,hs'⟩ := a.hs
  exact ⟨⟨k,s,hk',hs',fun _ => 0⟩,hk,hs⟩

end Wits.Gaussian.V13.Knots.Algo
