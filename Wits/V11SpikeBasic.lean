/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11RareSet
public import Wits.SharedObservation

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
structure Finite (μ : Measure ℝ) (S : ℝ → ℝ) : Prop where
  meas : Measurable S
  sq : Integrable (fun x => S x ^ 2) μ

def fitLaw (μ : Measure ℝ) (S : ℝ → ℝ) := post (μ.map S)
def error (μ : Measure ℝ) (S : ℝ → ℝ) := J μ 0 S (fitLaw μ S)
def reduced (μ : Measure ℝ) (K : ℝ) (S : ℝ → ℝ) := J μ K S (fitLaw μ S)

structure Moderate (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  grows : ∃ B ≥ 0, ∀ y, |h y| ≤ 2*|y|+B

theorem Finite.law (hs : Finite μ S) : IsProbabilityMeasure (μ.map S) :=
  (Measure.isProbabilityMeasure_map_iff hs.meas.aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure μ] in
theorem Finite.moment (hs : Finite μ S) :
    Integrable (fun x => x^2) (μ.map S) := by
  rw [integrable_map_measure (by fun_prop) hs.meas.aemeasurable]
  exact hs.sq

theorem Finite.growth (hs : Finite μ S) (y : ℝ) :
    |fitLaw μ S y| ≤ 2*|y| + Real.sqrt (∫ x, S x^2 ∂μ) := by
  letI := hs.law
  have h := post_growth hs.moment y
  rw [integral_map hs.meas.aemeasurable (by fun_prop)] at h
  exact h

theorem Finite.posterior (hs : Finite μ S) : Moderate (fitLaw μ S) := by
  letI := hs.law
  exact ⟨post_cont _,_,Real.sqrt_nonneg _,hs.growth⟩

omit [IsProbabilityMeasure μ] in
theorem Finite.difference (hs : Finite μ S) (ht : Finite μ T) :
    Integrable (fun x => (S x - T x)^2) μ := by
  refine ((hs.sq.add ht.sq).const_mul 2).mono'
    (((hs.meas.sub ht.meas).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_sq]
  linarith [sq_nonneg (S x+T x)]

theorem Moderate.risk (hc : Moderate h) : Continuous (R h) := by
  obtain ⟨_,hb,hg⟩ := hc.grows
  exact R_cont hc.cont hb hg

theorem Moderate.int (hc : Moderate h) (hs : Finite μ S) :
    Integrable (fun x => R h (S x)) μ := by
  obtain ⟨B,hb,hg⟩ := hc.grows
  refine ((hs.sq.const_mul 18).add (integrable_const (2*(2+B)^2))).mono'
    (hc.risk.measurable.comp hs.meas).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (R_nn _ _)]
  exact risk_quad hb hg _

theorem Moderate.adm (hc : Moderate h) (hs : Finite μ S)
    (hx : Integrable (fun x => x^2) μ) : Admissible μ S h := by
  obtain ⟨_,hb,hg⟩ := hc.grows
  exact ⟨hs.meas,hc.cont.measurable,hs.difference (T := id) ⟨measurable_id,hx⟩,
    product_integrable hs.meas hc.cont hb hg (hc.int hs)⟩

theorem error_row (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    error μ S = ∫ x, R (fitLaw μ S) (S x) ∂μ := by
  rw [error,J_row (hs.posterior.adm hs hx)]
  simp [row]

theorem error_le (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S)
    (hg : Moderate g) : error μ S ≤ ∫ x, R g (S x) ∂μ := by
  have h := refit hx (hg.adm hs hx) 0
  rw [J_row (hg.adm hs hx)] at h
  simpa [row,error,fitLaw] using h

theorem linear_moderate (hc : |c| ≤ 2) : Moderate (fun y => c*y) := by
  refine ⟨by fun_prop,0,le_rfl,fun y => ?_⟩
  rw [abs_mul,add_zero]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

end Spike

end Wits.Gaussian.V11
