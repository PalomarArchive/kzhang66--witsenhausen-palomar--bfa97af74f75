/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Move0
public import Wits.V11Move1
public import Wits.V11Move2
public import Wits.V11Move3

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem moving_rows {d : ℕ → ℝ → ℝ} (hk : 0 < K) (hc : ∀ n, Continuous (d n))
    (hh : Continuous h) (hb : 0 ≤ b) (hg : ∀ n y, |d n y| ≤ 2*|y|+b)
    (hhg : ∀ y, |h y| ≤ 2*|y|+b)
    (he : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (h y))) :
    Rows K (fun n => R (d n)) (R h) := by
  refine ⟨hk,fun _ _ => integral_nonneg fun _ => sq_nonneg _,
    fun n => risk_analytic (hc n) hb (hg n),risk_analytic hh hb hhg,?_,?_,?_,?_⟩
  · intro k s t hk' hs
    exact moving0 hc hh hb hg hhg he hk' hs
  · intro k s t hk' hs
    exact moving1 hc hh hb hg hhg he hk' hs
  · intro k s t hk' hs
    exact moving2 hc hh hb hg hhg he hk' hs
  · intro k s t hk' hs
    exact moving3 hc hh hb hg hhg he hk' hs

variable {plan : p.Plan}
theorem rows_from_output (w : plan.Output) {r : Bits} (ht : Tendsto w.e.seq atTop (𝓝 r))
    (ho : p.cost (p.T r) (p.d r) = p.optimum) :
    Rows (p.k^2) (fun n => R (refitted w n)) (R (p.d r)) := by
  obtain ⟨b,hb⟩ := refitted_growth w
  have hpos : 0 ≤ b := by simpa using (abs_nonneg _).trans (hb 0 0)
  have he (y : ℝ) : Tendsto (fun n => refitted w n y) atTop (𝓝 (p.d r y)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [refitted_selection w ht ho |y| ε hε] with n hn
    rw [Real.dist_eq]
    exact hn y le_rfl
  apply moving_rows p.Kpos _ (trial_cont _ _) hpos hb _ he
  · intro n
    letI : IsProbabilityMeasure (p.source.map (w.U n)) :=
      (Measure.isProbabilityMeasure_map_iff (w.along.adm n).sig.aemeasurable).mpr inferInstance
    exact post_cont _
  · exact fun y => le_of_tendsto (he y).abs (.of_forall fun n => hb n y)

end Wits.Gaussian.V11
