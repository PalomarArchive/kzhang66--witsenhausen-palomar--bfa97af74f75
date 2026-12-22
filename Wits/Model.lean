/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Wits.Jensen
public import Wits.Geometry

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Wits
namespace Gaussian

def unitFactor := (Real.sqrt (2*Real.pi))⁻¹

theorem norm_pos : 0 < unitFactor := by unfold unitFactor; positivity

theorem normalize (u y : ℝ) : gaussianPDFReal u 1 y = unitFactor * W y u := by
  unfold gaussianPDFReal unitFactor W
  rw [show (y-u)^2 = (u-y)^2 by ring]
  simp

def density (μ : Measure ℝ) (y : ℝ) := ∫ u, gaussianPDFReal u 1 y ∂μ
def densityLoss (μ : Measure ℝ) (h : ℝ → ℝ) (y : ℝ) :=
  ∫ u, (u-h y)^2 * gaussianPDFReal u 1 y ∂μ
def risk (μ : Measure ℝ) (h : ℝ → ℝ) := ∫ y, densityLoss μ h y

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem density_eq (μ : Measure ℝ) (y : ℝ) : density μ y = unitFactor * Z μ y := by
  simp only [density,normalize,integral_const_mul,Z]

theorem density_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    0 < density μ y := by rw [density_eq]; exact mul_pos norm_pos (Zpos μ y)

theorem score_normalized (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    post μ y = y + deriv (density μ) y / density μ y := by
  have e : density μ = fun v => unitFactor * Z μ v := funext (density_eq μ)
  rw [e, ((Zderiv μ y).const_mul unitFactor).deriv]
  have hz := (Zpos μ y).ne'
  have hh := norm_pos.ne'
  unfold post
  field_simp
  ring

theorem density_loss_eq (μ : Measure ℝ) (h : ℝ → ℝ) (y : ℝ) :
    densityLoss μ h y = unitFactor * loss μ y (h y) := by
  unfold densityLoss loss
  simp_rw [normalize,show ∀ u, (u-h y)^2 * (unitFactor * W y u) =
    unitFactor*((u-h y)^2*W y u) by intro; ring]
  exact integral_const_mul _ _

theorem excess_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ → ℝ) (y : ℝ) :
    densityLoss μ h y = densityLoss μ (post μ) y + (h y-post μ y)^2*density μ y := by
  rw [density_loss_eq,density_loss_eq,density_eq,projection μ y (h y)]
  ring

theorem proj_integrable {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable (densityLoss μ h)) :
    Integrable (fun y => (h y-post μ y)^2*density μ y) := by
  have hp : Continuous (post μ) := continuous_iff_continuousAt.mpr fun y =>
    (posterior_variance μ y).continuousAt
  have hd : Continuous (density μ) := by
    rw [show density μ = fun y => unitFactor * Z μ y from funext (density_eq μ)]
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun y => (Zderiv μ y).continuousAt)
  apply hi.mono' ((((hm.sub hp.measurable).pow_const 2).mul hd.measurable).aestronglyMeasurable)
  refine .of_forall fun y => ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (density_pos μ y).le),
    excess_density μ h y]
  apply le_add_of_nonneg_left
  rw [density_loss_eq]
  exact mul_nonneg norm_pos.le (loss_nonneg _ _ _)

/-- Equation (2.2) with the signal law as the prior. The effort cancels. -/
theorem projection_integrated {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Integrable (densityLoss μ h)) :
    risk μ h = risk μ (post μ) + ∫ y, (h y-post μ y)^2*density μ y := by
  have he := proj_integrable hm hi
  have hf : Integrable (densityLoss μ (post μ)) := by
    apply (hi.sub he).congr
    exact .of_forall fun y => by simp only [Pi.sub_apply]; linarith [excess_density μ h y]
  unfold risk
  rw [← integral_add hf he]
  exact integral_congr_ae (.of_forall (excess_density μ h))

theorem equality_iff {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable (densityLoss μ h)) :
    risk μ h = risk μ (post μ) ↔ h =ᵐ[volume] post μ := by
  rw [projection_integrated hm hi,add_eq_left]
  rw [integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (sq_nonneg _) (density_pos μ y).le)
    (proj_integrable hm hi)]
  constructor
  · intro he
    filter_upwards [he] with y hy
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_right (density_pos μ y).ne'))
  · intro he
    filter_upwards [he] with y hy
    simp [hy]
end Gaussian

theorem exists_measurable_best {K : ℝ} {R : ℝ → ℝ} (hk : 0 < K) (hr : Continuous R)
    (hn : ∀ v, 0 ≤ R v) : ∃ T : ℝ → ℝ, Measurable T ∧ ∀ x, Last K R x (T x) := by
  choose T hT using last_exists hk hr hn
  exact ⟨T,(mono_choice hk (fun x => (hT x).1)).measurable,hT⟩

theorem ae_unique {K : ℝ} {R S T : ℝ → ℝ} (hk : 0 < K)
    (μ : Measure ℝ) [NullSingletonClass μ] (hs : ∀ᵐ x ∂μ, Opt K R x (S x)) (ht : ∀ x, Opt K R x (T x)) :
    S =ᵐ[μ] T := by
  have h : ∀ᵐ x ∂μ, ¬∃ a b, Opt K R x a ∧ Opt K R x b ∧ a < b := by
    rw [ae_iff]
    simpa only [not_not] using (ties_countable hk R).measure_zero μ
  filter_upwards [h,hs] with x hx hS
  rcases lt_trichotomy (S x) (T x) with q|q|q
  · exact (hx ⟨_,_,hS,ht x,q⟩).elim
  · exact q
  · exact (hx ⟨_,_,ht x,hS,q⟩).elim

theorem integrated_excess {K Jstar : ℝ} {R S T : ℝ → ℝ} {μ : Measure ℝ}
    (hi : Integrable (fun x => row K R x (S x)) μ)
    (ht : Integrable (fun x => row K R x (T x)) μ)
    (hb : Jstar ≤ ∫ x, row K R x (T x) ∂μ) :
    (∫ x, row K R x (S x) - row K R x (T x) ∂μ) ≤ (∫ x, row K R x (S x) ∂μ)-Jstar := by
  rw [integral_sub hi ht]
  linarith

theorem optimal_identification {K : ℝ} {R S T : ℝ → ℝ} {μ : Measure ℝ} [NullSingletonClass μ]
    (hk : 0 < K) (hT : ∀ x, Opt K R x (T x))
    (hi : Integrable (fun x => row K R x (S x)) μ)
    (ht : Integrable (fun x => row K R x (T x)) μ)
    (hb : (∫ x, row K R x (S x) ∂μ) ≤ ∫ x, row K R x (T x) ∂μ) :
    S =ᵐ[μ] T := by
  have hn : (0 : ℝ → ℝ) ≤ (fun x => row K R x (S x)-row K R x (T x)) :=
    fun x => sub_nonneg.mpr (hT x _)
  have he : (∫ x, row K R x (S x)-row K R x (T x) ∂μ) = 0 := by
    exact le_antisymm (by rw [integral_sub hi ht]; linarith) (integral_nonneg hn)
  have hg := (integral_eq_zero_iff_of_nonneg hn (hi.sub ht)).mp he
  refine ae_unique hk μ ?_ hT
  filter_upwards [hg] with x hx
  exact fun v => (sub_eq_zero.mp hx).le.trans (hT x v)

end Wits
