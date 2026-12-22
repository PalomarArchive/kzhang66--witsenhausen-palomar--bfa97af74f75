/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndRestrict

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

variable {H : ℕ}

inductive Piecewise (p : Parameters) (A : ℝ → ℝ) (H : ℕ) : ℕ → ℝ → ℝ → Prop where
 | start : Piecewise p A H 0 (-(H:ℝ)) 0
 | add {s : ℕ} {x y w : ℝ} (u v : ℝ) : Piecewise p A H s x w →
     |x| ≤ H → |y| ≤ H → x ≤ y →
     Piecewise p A H (s+1) y (w+segment p A x y u v)

theorem reduce_box (h : Matches a p) (q : ℕ) (hr : Piecewise p ((output h).U q) H s x z) :
    ∃ w ≤ z, RealPlan p ((output h).U q) H (heightBox a H) s x w := by
  induction hr with
  | start => exact ⟨0,le_rfl,.start⟩
  | add u v _ hx hy hxy ih =>
    obtain ⟨w,hw,ht⟩ := ih
    obtain ⟨l,r,hl,hr,hh⟩ := unrestricted_cell h q hx hy hxy u v
    exact ⟨_,add_le_add hw hh,.add ht hx hy hxy hl hr⟩

def design (a : Plant) (q H : ℕ) (hm : 3 ≤ m) :=
  meshPlan a q H (heightBox a H) hm

theorem finite_rule (h : Matches a p) (q : ℕ) (hm : 3 ≤ m)
    (hr : Piecewise p ((output h).U q) H (m-2) (H:ℝ) z) :
    let R := heightBox a H
    let k := granularity a R hm
    let path := (design a q H hm).2
    Chain (m-2) (last k H) path ∧ path.length = m-2 ∧
      total (paid h q (tick k H) (offers k R) (costUnit m) (count k R)) path < z + 1/(m:ℝ)^6 := by
  obtain ⟨w,hw,ht⟩ := reduce_box h q hr
  obtain ⟨hc,hl,hb⟩ := design_bound h q (height_ge a H) hm ht
  exact ⟨hc,hl,hb.trans_le (add_le_add hw le_rfl)⟩

end Wits.Gaussian.V13.Design.Mesh
