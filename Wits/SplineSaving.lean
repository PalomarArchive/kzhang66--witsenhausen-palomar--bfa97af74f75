/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SplineRefit

@[expose] public section
/- A Gaussian majorant uniform in the spline, and the integrated rate. -/
open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Spline
open Transfer
set_option maxHeartbeats 1300000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T P : ℝ → ℝ} {D : Set ℝ} {K C A : ℝ}
def low (A C y : ℝ) := A*Real.exp (-((|y|+C)^2)/2)
def majorant (C y : ℝ) := C*(1+|y|)^4*Real.exp (-(max (|y|-C) 0)^2/2)
def budget (A C y : ℝ) := majorant C y ^2 / low A C y

theorem density_floor (hp : Measurable P) (hd : MeasurableSet D)
    (hb : ∀ x ∈ D, |P x| ≤ C) (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    low (μ.real D*unitFactor) C y ≤ density (μ.map P) y := by
  have h : density (μ.map P) y = den μ P y :=
    integral_map hp.aemeasurable (by apply Continuous.aestronglyMeasurable;unfold gaussianPDFReal;fun_prop)
  rw [h,den]
  apply le_trans _ (integral_mono_measure (Measure.restrict_le_self (s := D))
    (.of_forall (fun x => (kp P y x).le)) (ki μ hp y))
  have he : low (μ.real D*unitFactor) C y =
      ∫ _ in D, unitFactor*Real.exp (-((|y|+C)^2)/2) ∂μ := by
    rw [low,integral_const,smul_eq_mul,Measure.real,Measure.real,Measure.restrict_apply_univ,mul_assoc]
  rw [he]
  apply integral_mono_ae (integrable_const _) (ki μ hp y).restrict
  filter_upwards [ae_restrict_mem hd] with x hx
  rw [kern,normalize,W]
  have hz : |P x-y| ≤ |y|+C := (abs_sub _ _).trans (by linarith [hb x hx])
  have ha := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at ha
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) norm_pos.le

theorem exponent (hc : 0 ≤ C) (y : ℝ) :
    -(max (|y|-C) 0)^2+(|y|+C)^2/2 ≤ 10*C^2-1/4*y^2 := by
  rcases le_total C |y| with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [sq_nonneg (|y|-6*C),sq_abs y,sq_nonneg C]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith [sq_abs y,abs_nonneg y]

theorem power8 (y : ℝ) : (1+|y|)^8 ≤ 256*(1+y^8) := by
  rcases le_total |y| 1 with h|h
  · have he := pow_le_pow_left₀ (show 0 ≤ 1+|y| by positivity) (by linarith : 1+|y| ≤ 2) 8
    linarith [show 0 ≤ y^8 by positivity]
  have he := pow_le_pow_left₀ (show 0 ≤ 1+|y| by positivity) (by linarith : 1+|y| ≤ 2*|y|) 8
  rw [mul_pow,Even.pow_abs (by decide : Even 8)] at he
  linarith

theorem integrable_budget (ha : 0 < A) (hc : 0 ≤ C) : Integrable (budget A C) := by
  have h1 := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h2 : Integrable (fun y : ℝ => y^8*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (show (0:ℝ) < 1/4 by norm_num) (by norm_num : (-1:ℝ) < ↑(8:ℕ))
  apply ((h1.add h2).const_mul (C^2/A*256*Real.exp (10*C^2))).mono'
    (by apply Measurable.aestronglyMeasurable;unfold budget majorant low; fun_prop)
  filter_upwards with y
  rw [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg
    (by unfold budget majorant low;positivity : 0 ≤ budget A C y)]
  have he : budget A C y = C^2/A*((1+|y|)^8 *
      Real.exp (-(max (|y|-C) 0)^2+(|y|+C)^2/2)) := by
    unfold budget majorant low
    rw [mul_pow,mul_pow,← Real.exp_nat_mul,div_mul_eq_div_div]
    rw [div_eq_mul_inv _ (Real.exp _),← Real.exp_neg]
    push_cast
    rw [show -(max (|y|-C) 0)^2+(|y|+C)^2/2 = 2*(-(max (|y|-C) 0)^2/2) +
        -(-((|y|+C)^2)/2) by ring,Real.exp_add]
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (power8 y) (Real.exp_le_exp.mpr (exponent hc y))
    (Real.exp_pos _).le (by positivity)) (show 0 ≤ C^2/A by positivity)).trans
  rw [show 10*C^2-1/4*y^2 = 10*C^2+(-(1/4)*y^2) by ring,Real.exp_add]
  apply le_of_eq;ring

theorem saving {m : ℝ} (hm : 0 < m) (hc : 0 ≤ C) (hx : Integrable (fun x => x^2) μ)
    (ha : Admissible μ P (post (μ.map T))) (ht : Measurable T) (hd : MeasurableSet D)
    (hmass : 0 < μ.real D) (he : ∀ x ∉ D, P x = T x) (hb : ∀ x ∈ D, |P x| ≤ C)
    (hnum : ∀ y, |numerator μ D P T (post (μ.map T)) y| ≤ majorant C y / m^4) :
    let g := post (μ.map T)
    0 ≤ J μ K P g - J μ K P (post (μ.map P)) ∧
    J μ K P g - J μ K P (post (μ.map P)) ≤ (∫ y, budget (μ.real D*unitFactor) C y)/m^8 := by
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
  rw [sq_abs,div_pow,← pow_mul] at hq
  exact (div_le_div₀ (by positivity) hq hl (density_floor ha.sig hd hb μ y)).trans_eq
    (by unfold budget; ring)
end Wits.Gaussian.Spline
