/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Selection

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {plan : p.Plan}
def refitted (w : plan.Output) (n : ℕ) := p.fit (w.U n)
def Gamma (w : plan.Output) (n : ℕ) (A : ℝ → ℝ) := p.cost A (refitted w n) - lower w n

theorem fitted_cross (ha : Signal p A) (ht : Signal p T) : Admissible p.source A (p.fit T) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.aemeasurable).mpr inferInstance
  exact cross_admissible ha (post_cont _).measurable
    (post_growth (signal_moment p.source_moment.1 (fit_ok ht)).2.1)

theorem eq_cross (w : plan.Output) (n : ℕ) (ha : Signal p A) :
    Gamma w n A = fittedCost p A-lower w n+
      ∫ y, (p.fit A y-refitted w n y)^2*density (p.source.map A) y := by
  have had := fitted_cross ha (signal_sq (w.along.adm n))
  have he : p.cost A (refitted w n) = fittedCost p A+
      ∫ y, (refitted w n y-p.fit A y)^2*density (p.source.map A) y :=
    projection_formula p.source_moment.1 had _
  unfold Gamma
  rw [he,add_sub_right_comm]
  congr 1
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem refitted_growth (w : plan.Output) :
    ∃ b : ℝ, ∀ n y, |refitted w n y| ≤ 2*|y|+b := by
  let b := Real.sqrt (∫ x, major p.growthCap x ∂p.source)
  have hi : Integrable (major p.growthCap) p.source :=
    (p.source_moment.1.const_mul _).add (integrable_const _)
  refine ⟨b,fun n y => ?_⟩
  have ha := w.along.adm n
  letI : IsProbabilityMeasure (p.source.map (w.U n)) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨h1,h2,_⟩ := signal_moment p.source_moment.1 ha
  apply (post_growth h2 y).trans
  apply add_le_add le_rfl
  apply Real.sqrt_le_sqrt
  rw [integral_map ha.sig.aemeasurable (show AEStronglyMeasurable (fun u : ℝ => u^2) (p.source.map (w.U n)) from (measurable_id.pow_const 2).aestronglyMeasurable)]
  exact integral_mono h1 hi fun x => major_bound w.along.nonneg (w.along.signal n x)

theorem refitted_selection (w : plan.Output) {r : Bits}
    (ht : Tendsto w.e.seq atTop (𝓝 r)) (ho : p.cost (p.T r) (p.d r) = p.optimum) :
    LocalLimit (refitted w) (p.d r) := by
  have ht' : Tendsto (fun n => w.e.seq (n+1)) atTop (𝓝 r) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hs := p.signal_limit_ae ht' w.along.signal w.along.localS p.source
  have he := (local_densities (fun n => (w.along.adm n).sig) (p.decoded r).1.sig hs).2.2.1
  rw [p.optimal_receiver ho]
  exact he

theorem theorem_3_8_equivalence (w : plan.Output) {r : Bits}
    (ht : Tendsto w.e.seq atTop (𝓝 r)) (ho : p.cost (p.T r) (p.d r) = p.optimum)
    (V : ℕ → ℝ → ℝ) (hv : ∀ n, Signal p (V n)) :
    Tendsto (fun n => p.mse (V n) (p.fit (V n)) (p.T r) (p.d r)) atTop (𝓝 0) ↔
    Tendsto (fun n => Gamma w n (V n)) atTop (𝓝 0) := by
  obtain ⟨_,hb⟩ := refitted_growth w
  have h := cross_test w ho (fun n => (fit_ok (signal_sq (w.along.adm n))).recv)
    hb (refitted_selection w ht ho) V hv
  exact ⟨fun hm => h.1.mp (first_follows (fun n => fit_ok (hv n)) (p.decoded r).1 hm),
    fun hc => (h.2 hc).2⟩

end Wits.Gaussian.V11
