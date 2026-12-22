/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndSegmentLip

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

def costUnit (m : ℕ) : ℚ := 1/(m:ℚ)^6/(4*m)

theorem unit_pos (hm : 3 ≤ m) : 0 < costUnit m := by
  have hh : 0 < m := by omega
  unfold costUnit
  positivity

theorem find_scale (a : Plant) (R : ℕ) (hm : 3 ≤ m) :
    ∃ n, localLip a R * Algo.step n < costUnit m := by
  have hp : (0:ℝ) < costUnit m := by exact_mod_cast unit_pos hm
  have ht := step_zero.const_mul (localLip a R:ℝ)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  exact ⟨n,by exact_mod_cast hn⟩

def granularity (a : Plant) (R : ℕ) (hm : 3 ≤ m) : ℕ := Nat.find (find_scale a R hm)

theorem certified (a : Plant) (R : ℕ) (hm : 3 ≤ m) :
    (localLip a R:ℝ)*(Algo.step (granularity a R hm):ℝ) < costUnit m := by
  exact_mod_cast Nat.find_spec (find_scale a R hm)

end Wits.Gaussian.V13.Design.Mesh
