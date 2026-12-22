/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SwitchLimit
public import Wits.V11Moving

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def two_minima (K : ℝ) (Q : ℝ → ℝ) (x a b : ℝ) :=
  a < b ∧ Opt K Q x a ∧ Opt K Q x b ∧ (∀ v, Opt K Q x v → v = a ∨ v = b) ∧
  0 < 2*K + deriv (deriv Q) a ∧ 0 < 2*K + deriv (deriv Q) b

theorem of_curvature (hk : 0 < K) (hq : ∀ v, AnalyticAt ℝ Q v)
    (h : two_minima K Q x a b) : Switch K Q x a b := by
  obtain ⟨hab,hl,hr,hu,ha,hb⟩ := h
  have hd (v) (hv : 0 < 2*K+deriv (deriv Q) v) : deriv (inverseState K Q) v ≠ 0 := by
    rw [state_first hq]
    apply ne_of_gt
    field_simp
    linarith
  exact ⟨hab,hl,hr,hu,hd _ ha,hd _ hb⟩

theorem theorem_3_8 {plan : p.Plan} (w : plan.Output) :
    (∀ n A, Signal p A →
      p.act A (p.fit A) (w.U n) (p.fit (w.U n)) ≤
        Real.sqrt (Gamma w n A)+psi p (Gamma w n A)+psi p (upper w n-lower w n)) ∧
    ∃ r, Tendsto (Search.Machine.run w.scores) atTop (𝓝 r) ∧
      (∀ t, p.F t = p.optimum → Before r t) ∧
      Admissible p.source (p.T r) (p.d r) ∧
      p.cost (p.T r) (p.d r) = p.optimum ∧
      (∀ V : ℕ → ℝ → ℝ, (∀ n, Signal p (V n)) →
       (Tendsto (fun n => p.mse (V n) (p.fit (V n)) (p.T r) (p.d r)) atTop (𝓝 0) ↔
       Tendsto (fun n => Gamma w n (V n)) atTop (𝓝 0))) ∧
      ∃ B : ℕ → ℝ → ℝ, (∀ n x, Last (p.k^2) (R (refitted w n)) x (B n x)) ∧
        Tendsto (fun n => Gamma w n (B n)) atTop (𝓝 0) ∧
        Tendsto (fun n => p.mse (B n) (p.fit (B n)) (p.T r) (p.d r)) atTop (𝓝 0) ∧
        (∀ I : Set ℝ, IsCompact I → (∀ x ∈ I, AnalyticAt ℝ (p.T r) x) →
          (∀ x ∈ I, ∀ v, Opt (p.k^2) (R (p.d r)) x v → v = p.T r x) →
          uniform_two B (p.T r) I) ∧
        (∀ x a b, two_minima (p.k^2) (R (p.d r)) x a b → tracks B x a b) := by
  obtain ⟨_,_,r,ht,hr,ha,ho,_⟩ := p.theorem_4_1_limits w.e w.obj w.along
  obtain ⟨B,hb,hc,hd⟩ := theorem_3_8_curves w ht ho
  have s := rows_from_output w ht ho
  refine ⟨fun n A h => theorem_3_8_finite w n h,r,?_,hr,ha,ho,
    theorem_3_8_equivalence w ht ho,B,hb,hc,hd,?_,?_⟩
  · exact ht.congr' (.of_forall fun n =>
      (Search.Machine.identical_selection w.rational_input n).symm)
  · exact fun _ hi => s.on_branches hb (p.signal_last r) hi
  exact fun _ _ _ hs => s.tracks_switch (of_curvature s.pos s.final hs) hb

end Wits.Gaussian.V11
