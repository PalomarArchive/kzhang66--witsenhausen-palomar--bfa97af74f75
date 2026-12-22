/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndExpense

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

def stencil (a : Plant) (q : ℕ) (hm : 3 ≤ m) :=
  let H := outer m
  let R := heightBox a H
  let k := granularity a R hm
  layout a q (tick k H) (offers k R) (costUnit m) (count k R)

def cuts (a : Plant) (hm : 3 ≤ m) :=
  tick (granularity a (heightBox a (outer m)) hm) (outer m)

def atPoint (a : Plant) (q : ℕ) (hm : 3 ≤ m) :=
  rationalPaint (cuts a hm) (stencil a q hm) (design a q (outer m) hm).2

noncomputable def policy (a : Plant) (q : ℕ) (hm : 3 ≤ m) :=
  paint (cuts a hm) (stencil a q hm) (design a q (outer m) hm).2

theorem evaluate (a : Plant) (q : ℕ) (hm : 3 ≤ m) (w : ℚ) :
    (atPoint a q hm w:ℝ) = policy a q hm w := rationalPaint_cast _ _ _ _

theorem policy_ok (p : Parameters) (a : Plant) (q : ℕ) (hm : 3 ≤ m) :
    Signal p (policy a q hm) := paint_signal _ _ _ _

theorem route_ok (a : Plant) (q : ℕ) (hm : 3 ≤ m) :
    let k := granularity a (heightBox a (outer m)) hm
    Chain (m-2) (last k (outer m)) (design a q (outer m) hm).2 := by
  let R := heightBox a (outer m)
  let k := granularity a R hm
  let c := tableM a q (tick k (outer m)) (offers k R) (costUnit m) (count k R)
  have ht := (backtrack c (last k (outer m)) (m-3)).1
  rw [show m-3+1 = m-2 by omega] at ht
  exact ht

theorem policy_zero (a : Plant) (q : ℕ) (hm : 3 ≤ m) (hx : (outer m:ℝ) < |x|) :
    policy a q hm x = 0 := by
  refine outside_zero (tick_mono _ _) (route_ok a q hm) ?_
  unfold cuts
  rw [tick_start,tick_stop]
  exact fun ht => not_le.mpr hx (abs_le.mpr ⟨ht.1.le,ht.2⟩)

theorem policy_bound (h : Matches a p) (q : ℕ) (hm : 3 ≤ m)
    (hr : Piecewise p ((output h).U q) (outer m) (m-2) (outer m:ℝ) z) :
    let A := (output h).U q
    let T := policy a q hm
    Signal p T ∧ (design a q (outer m) hm).2.length + 2 = m ∧
    p.optimum ≤ fittedCost p T ∧ fittedCost p T ≤ p.cost T (p.fit A) ∧
    p.cost T (p.fit A) < z + tailBill p A m + 1/(m:ℝ)^6 := by
  intro A T
  have hs := policy_ok p a q hm
  have ha : Signal p A := signal_sq ((output h).along.adm q)
  obtain ⟨hc,hl,hb⟩ := finite_rule h q hm hr
  refine ⟨hs,hl ▸ ?_,cost_lower p.Kpos (fit_ok hs),
    refit p.source_moment.1 (fitted_cross hs ha) _,?_⟩
  · omega
  have he := full_cost ha hc (stencil a q hm)
  rw [show p.cost T (p.fit A) = _ from he]
  unfold stencil
  rw [by_route h q (tick_mono _ _) hc]
  rw [add_right_comm z]
  exact add_lt_add_left hb _

end Wits.Gaussian.V13.Design.Mesh
