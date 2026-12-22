/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Modulus

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {plan : p.Plan}
theorem within_one (w : plan.Output) (n : ℕ) :
    Observe.prior (p.source.map (w.U n)) (Observe.budget p) := by
  apply Observe.prior_budget (w.along.adm n)
  unfold Observe.delta
  have h := stage_upper w n
  have h' : (1/2:ℝ)^(n+1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  linarith [(stage_lower w).1 n,h.1,h.2]

theorem theorem_3_8_finite (w : plan.Output) (n : ℕ) (ha : Signal p A) :
    p.act A (p.fit A) (w.U n) (p.fit (w.U n)) ≤
      Real.sqrt (Gamma w n A)+psi p (Gamma w n A)+psi p (upper w n-lower w n) := by
  have hu := signal_sq (w.along.adm n)
  obtain ⟨B,hb,hc,_⟩ := best_response hu
  have hl := Field.response_control hu (within_one w n) hc hb
  have ht : p.cost (w.U n) (p.fit (w.U n)) ≤ upper w n :=
    (refit p.source_moment.1 (w.along.adm n) _).trans (stage_upper w n).1
  exact cross_distance hl (fitted_cross ha hu) (fit_ok hu) ((stage_lower w).1 n)
    le_rfl (sub_le_sub ht le_rfl)

theorem theorem_3_8_test (w : plan.Output) :
    ∃ r, Tendsto (Search.Machine.run w.scores) atTop (𝓝 r) ∧
      (∀ t, p.F t = p.optimum → Before r t) ∧
      p.cost (p.T r) (p.d r) = p.optimum ∧
      (∀ V : ℕ → ℝ → ℝ, (∀ n, Signal p (V n)) →
       (Tendsto (fun n => p.mse (V n) (p.fit (V n)) (p.T r) (p.d r)) atTop (𝓝 0) ↔
       Tendsto (fun n => Gamma w n (V n)) atTop (𝓝 0))) ∧
      ∃ B : ℕ → ℝ → ℝ, (∀ n x, Last (p.k^2) (R (refitted w n)) x (B n x)) ∧
        Tendsto (fun n => Gamma w n (B n)) atTop (𝓝 0) ∧
        Tendsto (fun n => p.mse (B n) (p.fit (B n)) (p.T r) (p.d r)) atTop (𝓝 0) := by
  obtain ⟨_,_,r,ht,hr,_,ho,_⟩ := p.theorem_4_1_limits w.e w.obj w.along
  refine ⟨r,?_,hr,ho,theorem_3_8_equivalence w ht ho,theorem_3_8_curves w ht ho⟩
  exact ht.congr' (.of_forall fun n =>
    (Search.Machine.identical_selection w.rational_input n).symm)

end Wits.Gaussian.V11
