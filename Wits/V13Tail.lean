/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13LawGain

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Tail
open Refit
def weight (u v : ℝ) := (1+u^2+v^2)*min 1 ((u-v)^2)
def τ (p : Parameters) (r : ℝ) (S T : ℝ → ℝ) :=
  ∫ x in {x | r < |x|}, weight (Refit.ordered p (p.source.map S) x) (T x) ∂p.source

theorem bounds (u v : ℝ) : 0 ≤ weight u v ∧ (u-v)^2 ≤ 2*weight u v ∧ weight u v ≤ 1+u^2+v^2 := by
  unfold weight
  refine ⟨by positivity,?_,mul_le_of_le_one_right (by positivity) (min_le_left _ _)⟩
  rcases le_total 1 ((u-v)^2) with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (u+v)]
  rw [min_eq_right h]
  nlinarith [mul_nonneg (show 0 ≤ u^2+v^2 by positivity) (sq_nonneg (u-v))]

theorem sorted_τ (p : Parameters) (r : ℝ) (ht : Signal p U) (hm : Monotone U) (T : ℝ → ℝ) :
    τ p r U T = ∫ x in {x | r < |x|}, weight (U x) (T x) ∂p.source := by
  unfold τ
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (unique_order p hm ht)] with x hx using by rw [hx]

theorem zero_tail (p : Parameters) (r : ℝ) (S T : ℝ → ℝ)
    (he : ∀ᵐ x ∂p.source, r < |x| → Refit.ordered p (p.source.map S) x = T x) : τ p r S T = 0 := by
  have hz : (fun x => weight (Refit.ordered p (p.source.map S) x) (T x)) =ᵐ[
      p.source.restrict {x | r < |x|}] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (measurableSet_lt measurable_const (continuous_id.abs.measurable))] with x hx h
    simp [weight,hx h]
  rw [τ,integral_congr_ae hz,integral_zero]

theorem τ_same (ht : Signal p T) (hm : Monotone T)
    (he : p.source.map U = p.source.map T) (r : ℝ) : τ p r U T = 0 :=
  zero_tail _ _ _ _ (by
    rw [he]
    filter_upwards [unique_order p hm ht] with x hx using fun _ => hx)

theorem B13 (hu : Signal p U) (hm : Monotone U) (ht : Signal p T) (r : ℝ) :
    (∫ x in {x | r < |x|}, (U x-T x)^2 ∂p.source) ≤ 2*τ p r U T := by
  have hi : Integrable (fun x => weight (U x) (T x)) p.source := by
    have h1 := hu.1
    have h2 := ht.1
    apply (((integrable_const (1:ℝ)).add hu.2).add ht.2).mono' (by apply Measurable.aestronglyMeasurable; unfold weight;fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (bounds _ _).1]
    exact (bounds _ _).2.2
  rw [sorted_τ p r hu hm,← integral_const_mul]
  exact integral_mono (first_int hu ht).integrableOn (hi.integrableOn.const_mul _)
    (fun _ => (bounds _ _).2.1)

def normalized (p : Parameters) (U T : ℝ → ℝ) (b y : ℝ) :=
  Real.sqrt (density (p.source.map U) y)*(p.fit U y-p.fit T y)/b

theorem B14 (hu : Signal p U) (ht : Signal p T) (hb : 0 < b)
    (hc : b^2 = p.cost U (p.fit T)-p.optimum) :
    Integrable (fun y => normalized p U T b y^2) ∧
    (∫ y, normalized p U T b y^2) = 1-(p.cost U (p.fit U)-p.optimum)/b^2 := by
  letI : IsProbabilityMeasure (p.source.map U) := (Measure.isProbabilityMeasure_map_iff hu.1.aemeasurable).mpr inferInstance
  have h := fitted_cross hu ht
  have hi := proj_integrable h.recv (law_risk h).1
  have he (y : ℝ) : normalized p U T b y^2 =
      (p.fit T y-p.fit U y)^2*density (p.source.map U) y / b^2 := by
    rw [normalized,div_pow,mul_pow,Real.sq_sqrt (density_pos _ _).le]
    ring
  simp_rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  have hh : p.cost U (p.fit T) = p.cost U (p.fit U) +
      ∫ y, (p.fit T y-p.fit U y)^2*density (p.source.map U) y :=
    projection_formula p.source_moment.1 h _
  field_simp
  linarith
end Tail

end Wits.Gaussian.V13
