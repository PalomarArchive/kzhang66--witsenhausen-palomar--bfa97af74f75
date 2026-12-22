/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Execution
public import Wits.V11Screen

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def lower {plan : p.Plan} (w : plan.Output) (n : ℕ) : ℝ := w.e.z n-η n/2
theorem stage_lower {plan : p.Plan} (w : plan.Output) :
    (∀ n, lower w n ≤ p.optimum) ∧ Tendsto (lower w) atTop (𝓝 p.optimum) := by
  have h (n) := p.score_bounds w.e w.obj n
  refine ⟨fun n => (h n).1,?_⟩
  have h' : Tendsto (fun n => p.optimum-η n) atTop (𝓝 p.optimum) :=
    by simpa using tendsto_const_nhds (x := p.optimum) |>.sub eta_lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds _ (fun n => (h n).1)
  intro n
  change p.optimum-η n ≤ w.e.z n-η n/2
  linarith [(h n).2]

theorem cross_test {plan : p.Plan} (w : plan.Output) {r : Bits} (ho : p.cost (p.T r) (p.d r) = p.optimum)
    {d : ℕ → ℝ → ℝ} (hh : ∀ n, Measurable (d n)) (hb : ∀ n y, |d n y| ≤ 2*|y|+b)
    (hl : LocalLimit d (p.d r))
    (V : ℕ → ℝ → ℝ) (hv : ∀ n, Signal p (V n)) :
    let C := fun n => p.cost (V n) (d n)-lower w n
    (Tendsto (fun n => firstSq p (V n) (p.T r)) atTop (𝓝 0) ↔ Tendsto C atTop (𝓝 0)) ∧
      (Tendsto C atTop (𝓝 0) →
        Tendsto (fun n => p.mse (V n) (d n) (p.T r) (p.d r)) atTop (𝓝 0) ∧
        Tendsto (fun n => p.mse (V n) (p.fit (V n)) (p.T r) (p.d r)) atTop (𝓝 0)) := by
  have ha (n) := cross_admissible (hv n) (hh n) (hb n)
  have hr := (p.decoded r).1
  have h₀ := (stage_lower w).2
  have h1 (h : Tendsto (fun n => p.cost (V n) (d n)-lower w n) atTop (𝓝 0)) :
      Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 p.optimum) := by
    simpa using h.add h₀
  refine ⟨⟨fun h => ?_,fun h => first_follows ha hr (execution_backward ha hb hl (h1 h))⟩,?_⟩
  · simpa [ho] using (cost_continuity ha hr hb hl (trial_cont _ _) h).sub h₀
  · intro h
    have he := execution_backward ha hb hl (h1 h)
    exact ⟨he,refitting_convergence ha hr (h1 h) he⟩

theorem proposition_S20_2 {plan : p.Plan} (w : plan.Output) :
    ∃ r, Tendsto w.e.seq atTop (𝓝 r) ∧ (∀ t, p.F t = p.optimum → Before r t) ∧
      p.cost (p.T r) (p.d r) = p.optimum ∧ p.d r = p.fit (p.T r) ∧
      ∀ V : ℕ → ℝ → ℝ, (∀ n, Signal p (V n)) →
      let C := fun n => p.cost (V n) (w.d n)-lower w n
      (Tendsto (fun n => firstSq p (V n) (p.T r)) atTop (𝓝 0) ↔ Tendsto C atTop (𝓝 0)) ∧
      (Tendsto C atTop (𝓝 0) →
        Tendsto (fun n => p.mse (V n) (w.d n) (p.T r) (p.d r)) atTop (𝓝 0) ∧
        Tendsto (fun n => p.mse (V n) (p.fit (V n)) (p.T r) (p.d r)) atTop (𝓝 0)) := by
  obtain ⟨_,_,r,ht,hr,_,ho,_,_,hl,_⟩ := p.theorem_4_1_limits w.e w.obj w.along
  exact ⟨r,ht,hr,ho,p.optimal_receiver ho,cross_test w ho
    (fun n => (w.along.adm n).recv) w.along.receive hl⟩

end Wits.Gaussian.V11
