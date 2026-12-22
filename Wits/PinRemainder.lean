/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinEdgeBound

@[expose] public section
open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Spline
open Transfer
set_option maxHeartbeats 1600000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T P h : ℝ → ℝ}
  {D : Set ℝ} {K : ℝ}
theorem numerator_minus {q d : ℝ → ℝ} {u v : ℝ} (hp : Measurable P) (ht : Measurable T)
    (D : Set ℝ) (h : ℝ → ℝ) (y : ℝ) (hv : 0 ≤ v)
    (hi : IntegrableOn (fun x => (P x-T x)*q x) D μ)
    (he : ∀ x ∈ D, |P x-T x| ≤ u) (hm : MeasurableSet D)
    (h1 : ∀ x ∈ D, |d x-q x| ≤ v*u)
    (h2 : ∀ x ∈ D, |psi h y (P x)-psi h y (T x)-(P x-T x)*d x| ≤ v*(P x-T x)^2) :
    |numerator μ D P T h y - ∫ x in D, (P x-T x)*q x ∂μ| ≤ 2*v*u^2 := by
  have i : IntegrableOn (fun x => psi h y (P x)-psi h y (T x)) D μ :=
    ((psi_at μ hp h y).1.sub (psi_at μ ht h y).1).integrableOn
  unfold numerator
  rw [← integral_sub i hi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (i.sub hi).norm (integrable_const (2*v*u^2)) ?_).trans
  · rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by
      simp only [Measure.real,Measure.restrict_apply_univ]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ D) : μ D ≤ μ univ)).trans (by simp))
  filter_upwards [ae_restrict_mem hm] with x hx
  exact (Real.norm_eq_abs _).le.trans (local_orthogonal (he x hx) (h1 x hx) (h2 x hx) hv)
theorem savingScale {m : ℝ} (hm : 0 < m) (hc : 0 ≤ C) (hx : Integrable (fun x => x^2) μ)
    (ha : Admissible μ P (post (μ.map T))) (ht : Measurable T) (hd : MeasurableSet D)
    (hmass : 0 < μ.real D) (he : ∀ x ∉ D, P x = T x) (hb : ∀ x ∈ D, |P x| ≤ C)
    (hnum : ∀ y, |numerator μ D P T (post (μ.map T)) y| ≤ majorant C y / m) :
    let g := post (μ.map T)
    0 ≤ J μ K P g - J μ K P (post (μ.map P)) ∧
    J μ K P g - J μ K P (post (μ.map P)) ≤ (∫ y, budget (μ.real D*unitFactor) C y)/m^2 := by
  intro g
  refine ⟨sub_nonneg.mpr (refit hx ha K),?_⟩
  have hA := mul_pos hmass norm_pos
  rw [refit_identity hx ha ht hd he K,← integral_div]
  haveI : IsProbabilityMeasure (μ.map P) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  apply integral_mono_of_nonneg (.of_forall (fun y => div_nonneg (sq_nonneg _) (density_pos _ y).le))
    ((integrable_budget hA hc).div_const _)
  filter_upwards with y
  have hl : 0 < low (μ.real D*unitFactor) C y := mul_pos hA (Real.exp_pos _)
  have hq := pow_le_pow_left₀ (abs_nonneg _) (hnum y) 2
  rw [sq_abs,div_pow] at hq
  exact (div_le_div₀ (by positivity) hq hl (density_floor ha.sig hd hb μ y)).trans_eq
    (by unfold budget; ring)
end Wits.Gaussian.Spline

