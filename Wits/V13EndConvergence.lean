/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndMain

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

theorem selected_cost (h : Matches a p) :
    Tendsto (fun m => p.cost (designSignal a m) (refitted (output h) (stageIndex m)))
       atTop (𝓝 p.optimum) ∧
    Tendsto (fun m => fittedCost p (designSignal a m)) atTop (𝓝 p.optimum) := by
  have hx : Tendsto (fun m : ℕ => (m:ℝ)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ht := hx.const_div_atTop 1
  have hu := ((((tendsto_const_nhds (x := p.optimum)).add ht).add (flat_limit p)).add
    (tail_unscaled h)).add ht
  simp only [add_zero] at hu
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_ge_atTop 3] with m hm
      have hh := coarse_comparison h hm
      exact hh.1.trans hh.2.1
    filter_upwards [eventually_ge_atTop 3] with m hm
    exact (coarse_comparison h hm).2.2.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 3] with m hm
    exact (coarse_comparison h hm).1
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hh := coarse_comparison h hm
  exact hh.2.1.trans hh.2.2.le

theorem selected_actions (h : Matches a p) :
    let w := output h
    ∃ t, Tendsto w.e.seq atTop (𝓝 t) ∧ (∀ u, p.orderedModel.F u = p.optimum → Before t u) ∧
      p.cost (p.orderedModel.T t) (p.orderedModel.d t) = p.optimum ∧
      Tendsto (fun m => p.mse (designSignal a m) (p.fit (designSignal a m))
        (p.orderedModel.T t) (p.orderedModel.d t)) atTop (𝓝 0) := by
  intro w
  obtain ⟨t,ht,hs,ho,_⟩ := proposition_S20_2 w
  refine ⟨t,ht,hs,ho,?_⟩
  have ha (m : ℕ) := fitted_cross (p := p.orderedModel) (design_signal p.orderedModel a m)
    (signal_sq (w.along.adm (stageIndex m)))
  obtain ⟨b,hb⟩ := refitted_growth w
  have hq : Tendsto stageIndex atTop atTop := order_large
  have hl : LocalLimit (fun m => refitted w (stageIndex m)) (p.orderedModel.d t) :=
    fun M ε hε => hq.eventually (refitted_selection w ht ho M ε hε)
  have hc := (selected_cost h).1
  exact refitting_convergence ha (p.orderedModel.decoded t).1 hc
    (execution_backward ha (fun m => hb (stageIndex m)) hl hc)

end Wits.Gaussian.V13.Design.Mesh
