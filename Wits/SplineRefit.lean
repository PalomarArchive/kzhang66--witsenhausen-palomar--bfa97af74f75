/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SplineCell
public import Wits.CompareMeans

@[expose] public section
/- The numerator identity in S17.1 on the actual source measure. The
   first-order term vanishes after subtracting an admissible test spline. -/
open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Spline
open Transfer
set_option maxHeartbeats 1600000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T P h : ℝ → ℝ}
  {D : Set ℝ} {K : ℝ}
def psi (h : ℝ → ℝ) (y v : ℝ) := (v-h y)*gaussianPDFReal v 1 y
def numerator (μ : Measure ℝ) (D : Set ℝ) (P T h : ℝ → ℝ) (y : ℝ) :=
  ∫ x in D, psi h y (P x) - psi h y (T x) ∂μ

theorem psi_at (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : Measurable P)
    (h : ℝ → ℝ) (y : ℝ) :
    Integrable (fun x => psi h y (P x)) μ ∧
    (∫ x, psi h y (P x) ∂μ) = (post (μ.map P) y-h y)*density (μ.map P) y := by
  haveI : IsProbabilityMeasure (μ.map P) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have he : (fun x => psi h y (P x)) =
      fun x => (y-h y)*kern P y x - wt P noz (x,y) := by
    ext x; unfold psi wt noz kern;ring
  rw [he]
  have hi := (ki μ hp y).const_mul (y-h y)
  have hj := iz μ hp y
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_const_mul]
  have ed : density (μ.map P) y = den μ P y :=
    integral_map hp.aemeasurable (by apply Continuous.aestronglyMeasurable; unfold gaussianPDFReal;fun_prop)
  have ez : (post (μ.map P) y) = y - lift μ P noz y / den μ P y := by
    have he' := posterior_noise μ hp (0,y-P 0)
    simpa only [Transfer.H,est,obs,add_sub_cancel,Transfer.cond] using he'
  change (y-h y)*den μ P y - lift μ P noz y = _
  rw [ez,ed]
  have hn := (dp (μ := μ) (Measure.measure_univ_pos.mp (by simp)) hp y).ne'
  field_simp
  ring

theorem numerator_eq (hp : Measurable P) (ht : Measurable T) (hd : MeasurableSet D)
    (he : ∀ x ∉ D, P x = T x) (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    let g := post (μ.map T)
    numerator μ D P T g y = (post (μ.map P) y - g y)*density (μ.map P) y := by
  intro g
  obtain ⟨ip,ep⟩ := psi_at μ hp g y
  obtain ⟨it,et⟩ := psi_at μ ht g y
  have i : Integrable (fun x => psi g y (P x) - psi g y (T x)) μ := ip.sub it
  have hz : (∫ x in Dᶜ, psi g y (P x) - psi g y (T x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hd.compl] with x hx
    simp only [he x hx,sub_self,Pi.zero_apply]
  have h1 := integral_add_compl hd i
  rw [hz,add_zero,integral_sub ip it,ep,et] at h1
  simpa only [g,sub_self,zero_mul,sub_zero,numerator] using h1

theorem refit_identity (hx : Integrable (fun x => x^2) μ)
    (ha : Admissible μ P (post (μ.map T))) (ht : Measurable T) (hd : MeasurableSet D)
    (he : ∀ x ∉ D, P x = T x) (K : ℝ) :
    let g := post (μ.map T)
    J μ K P g - J μ K P (post (μ.map P)) =
      ∫ y, (numerator μ D P T g y)^2/density (μ.map P) y := by
  intro g
  haveI : IsProbabilityMeasure (μ.map P) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  rw [projection_formula hx ha,add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards with y
  unfold g
  rw [numerator_eq ha.sig ht hd he μ y,sub_sq_comm (post (μ.map T) y)]
  have hp := (density_pos (μ.map P) y).ne'
  field_simp

theorem local_orthogonal {p t w c d u v : ℝ}
    (he : |p-t| ≤ u) (h1 : |d-w| ≤ v*u)
    (h2 : |c-(p-t)*d| ≤ v*(p-t)^2) (hv : 0 ≤ v) :
    |c-(p-t)*w| ≤ 2*v*u^2 := by
  have h3 := mul_le_mul he h1 (abs_nonneg _) ((abs_nonneg _).trans he)
  rw [← abs_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he 2) hv
  rw [sq_abs] at h4
  rw [show c-(p-t)*w = c-(p-t)*d+(p-t)*(d-w) by ring]
  apply (abs_add_le _ _).trans
  linarith

theorem numerator_estimate {q d : ℝ → ℝ} {u v : ℝ} (hp : Measurable P) (ht : Measurable T)
    (D : Set ℝ) (h : ℝ → ℝ) (y : ℝ) (hv : 0 ≤ v)
    (hi : IntegrableOn (fun x => (P x-T x)*q x) D μ)
    (ho : (∫ x in D, (P x-T x)*q x ∂μ) = 0)
    (he : ∀ x ∈ D, |P x-T x| ≤ u) (hm : MeasurableSet D)
    (h1 : ∀ x ∈ D, |d x-q x| ≤ v*u)
    (h2 : ∀ x ∈ D, |psi h y (P x)-psi h y (T x)-(P x-T x)*d x| ≤ v*(P x-T x)^2) :
    |numerator μ D P T h y| ≤ 2*v*u^2 := by
  have i : IntegrableOn (fun x => psi h y (P x)-psi h y (T x)) D μ :=
    ((psi_at μ hp h y).1.sub (psi_at μ ht h y).1).integrableOn
  unfold numerator
  rw [← sub_zero (∫ x in D, psi h y (P x)-psi h y (T x) ∂μ),← ho,← integral_sub i hi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (i.sub hi).norm (integrable_const (2*v*u^2)) ?_).trans
  · rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by
      simp only [Measure.real,Measure.restrict_apply_univ]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ D) : μ D ≤ μ univ)).trans (by simp))
  filter_upwards [ae_restrict_mem hm] with x hx
  exact (Real.norm_eq_abs _).le.trans (local_orthogonal (he x hx) (h1 x hx) (h2 x hx) hv)
end Wits.Gaussian.Spline
