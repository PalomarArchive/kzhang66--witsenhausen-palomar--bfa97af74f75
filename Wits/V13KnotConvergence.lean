/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotComplete

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

variable {plan : p.Plan} (w : plan.Output) {q m : ℕ → ℕ} {τ : ℕ → ℝ}

theorem stage_limit (hq : Tendsto q atTop atTop) (hm : Tendsto m atTop atTop)
    (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun i => target w (q i) (m i) (τ i)) atTop (𝓝 0) := by
  have he : Tendsto (fun i => upper w (q i)-lower w (q i)) atTop (𝓝 0) := by
    have hp : Tendsto (fun i => (1/2:ℝ)^(q i+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp ((tendsto_add_atTop_nat 1).comp hq)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    · intro i
      exact sub_nonneg.mpr (((stage_lower w).1 _).trans
        ((cost_lower p.Kpos (w.along.adm _)).trans (stage_upper w _).1))
    exact fun i => (stage_upper w _).2
  have hx : Tendsto (fun i => (m i:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hm)
  simpa [target] using (he.add (hx.const_div_atTop (budget p (size p)))).add ht

theorem joint_convergence :
    ∃ t, Tendsto w.e.seq atTop (𝓝 t) ∧ (∀ u, p.F u = p.optimum → Before t u) ∧
      p.cost (p.T t) (p.d t) = p.optimum ∧
      ∀ (q m : ℕ → ℕ) (τ : ℕ → ℝ) (V : ℕ → ℝ → ℝ),
      Tendsto q atTop atTop → Tendsto m atTop atTop → Tendsto τ atTop (𝓝 0) →
      (∀ i, Signal p (V i)) → (∀ i, Gamma w (q i) (V i) ≤ target w (q i) (m i) (τ i)) →
      Tendsto (fun i => p.mse (V i) (p.fit (V i)) (p.T t) (p.d t)) atTop (𝓝 0) := by
  obtain ⟨t,ht,hs,ho,_⟩ := proposition_S20_2 w
  refine ⟨t,ht,hs,ho,?_⟩
  intro q m τ V hq hm hτ hv hu
  have ha (i : ℕ) := fitted_cross (hv i) (signal_sq (w.along.adm (q i)))
  have hg : Tendsto (fun i => Gamma w (q i) (V i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (stage_limit w hq hm hτ) _ hu
    intro i
    exact sub_nonneg.mpr (((stage_lower w).1 _).trans (cost_lower p.Kpos (ha i)))
  have hcost : Tendsto (fun i => p.cost (V i) (refitted w (q i))) atTop (𝓝 p.optimum) := by
    simpa [Gamma,Function.comp_def] using hg.add ((stage_lower w).2.comp hq)
  obtain ⟨b,hb⟩ := refitted_growth w
  have hl : LocalLimit (fun i => refitted w (q i)) (p.d t) :=
    fun M ε hε => hq.eventually (refitted_selection w ht ho M ε hε)
  exact refitting_convergence ha (p.decoded t).1 hcost
    (execution_backward ha (fun i => hb (q i)) hl hcost)
end Knots

end Wits.Gaussian.V13
