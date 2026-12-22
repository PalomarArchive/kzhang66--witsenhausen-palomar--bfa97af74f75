/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndOrder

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

variable {plan : p.Plan} {w : plan.Output} {r₀ : Bits}

theorem retained_bound (hp : w.e.pass q r₀) :
    let A := via w.e w.S q r₀
    0 ≤ Knots.L p A-p.optimum ∧ Knots.L p A-p.optimum ≤ 4*η q := by
  intro A
  have ha := w.approximation.adm q r₀
  obtain ⟨B,hb,hc,hd⟩ := best_response (signal_sq ha)
  have h : Response p A B := ⟨signal_sq ha,signal_sq hc,hb⟩
  have he : p.cost B (p.fit A) ≤ p.cost A (via w.e w.h q r₀) :=
    hd.trans (refit p.source_moment.1 ha _)
  have hl := (stage_lower w).1 q
  have hu := he.trans (w.cost q r₀)
  change w.e.scoreAt q r₀ ≤ w.e.z q+3*η q at hp
  unfold lower at hl
  rw [lower_eq h]
  exact ⟨sub_nonneg.mpr (cost_lower p.Kpos hc),by linarith only [hl,hu,hp]⟩

theorem selected_bound (w : plan.Output) (q : ℕ) :
    0 ≤ Knots.L p (w.U q)-p.optimum ∧ Knots.L p (w.U q)-p.optimum ≤ 4*η q := by
  have h := retained_bound (w := w) (w.e.rule q).1.2.1
  simp only [via,(w.e.rule q).1.1] at h
  exact h

theorem all_retained (w : plan.Output) (hm : 3 ≤ m) :
    let q := orderM m-1
    (∀ b : Bits, w.e.pass q b →
       0 ≤ Knots.L p (via w.e w.S q b)-p.optimum ∧
       Knots.L p (via w.e w.S q b)-p.optimum ≤ 4*η q) ∧
    4*η q ≤ 1/(m:ℝ)^6 := by
  intro q
  exact ⟨fun _ h => retained_bound (w := w) h,tol_bound hm⟩

end Wits.Gaussian.V13.Design.Mesh
