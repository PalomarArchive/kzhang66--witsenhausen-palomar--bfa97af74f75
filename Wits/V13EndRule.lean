/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndRound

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

variable {k R H : ℕ}

inductive RealPlan (p : Parameters) (A : ℝ → ℝ) (H R : ℕ) : ℕ → ℝ → ℝ → Prop where
 | start : RealPlan p A H R 0 (-(H:ℝ)) 0
 | add {s : ℕ} {x y u v w : ℝ} : RealPlan p A H R s x w →
     |x| ≤ H → |y| ≤ H → x ≤ y → |u| ≤ R → |v| ≤ R →
     RealPlan p A H R (s+1) y (w+segment p A x y u v)

theorem round_plan (h : Matches a p) (q : ℕ) (hr : H ≤ R) {e : ℚ}
    (he : (localLip a R:ℝ)*(Algo.step k:ℝ) < e)
    (ht : RealPlan p ((output h).U q) H R s x z) :
    Benchmark p ((output h).U q) (tick k H) (offers k R) (count k R) e s (floorIndex k H x) z := by
  induction ht with
  | start =>
    rw [floor_left]
    exact .start
  | add _ hx hy hxy hu hv ih =>
    exact .add ih (floor_mono k H hxy) (mesh_coverage h q hr hx hy hu hv he)

def meshPlan (a : Plant) (q H R : ℕ) (hm : 3 ≤ m) : Entry :=
  let k := granularity a R hm
  let c := tableM a q (tick k H) (offers k R) (costUnit m) (count k R)
  solve c (last k H) (m-3)

theorem design_bound (h : Matches a p) (q : ℕ) (hr : H ≤ R) (hm : 3 ≤ m)
    (ht : RealPlan p ((output h).U q) H R (m-2) (H:ℝ) z) :
    let k := granularity a R hm
    let path := (meshPlan a q H R hm).2
    Chain (m-2) (last k H) path ∧ path.length = m-2 ∧
      total (paid h q (tick k H) (offers k R) (costUnit m) (count k R)) path < z + 1/(m:ℝ)^6 := by
  have hb := round_plan h q hr (certified a R hm) ht
  rw [floor_right] at hb
  exact within_budget h q (tick_mono _ _) (unit_pos hm) hm (by simp [costUnit]) hb

end Wits.Gaussian.V13.Design.Mesh
