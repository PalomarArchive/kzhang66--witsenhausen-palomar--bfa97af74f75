/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.IntervalQuad

@[expose] public section
/- Relate finite rational quadrature to an actual half-open cell.
   The normalising constant cancels in the eventual ratio. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Wits.Gaussian.Quad
set_option maxHeartbeats 1400000
noncomputable section
theorem cell_integral {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ico a b) = ∫ x in a..b, gaussianPDFReal 0 v x := by
  rw [← integral_indicator_one measurableSet_Ico,integral_gaussianReal_eq_integral_smul hv,
    intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico,← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Ico a b <;> simp [h]

theorem mass_shape {a b : ℝ} (hab : a ≤ b) :
    noise.real (Ico a b) = unitFactor*(∫ x in a..b, shape x) := by
  rw [noise,cell_integral one_ne_zero hab,← intervalIntegral.integral_const_mul]
  have h : (fun x => gaussianPDFReal 0 1 x) = fun x => unitFactor*shape x := by
    funext x
    rw [normalize,W,shape,zero_sub,neg_sq,neg_div]
  exact congrArg (fun f => ∫ x in a..b, f x) h

theorem scale_cell (p : Parameters) {a b : ℝ} (hab : a ≤ b) :
    p.source.real (Ico a b) = noise.real (Ico (a/p.σ) (b/p.σ)) := by
  have hs := p.hs
  have he (x : ℝ) : gaussianPDFReal 0 (⟨p.σ^2,sq_nonneg _⟩ : ℝ≥0) x =
      p.σ⁻¹ * gaussianPDFReal 0 1 (x*p.σ⁻¹) := by
    simp only [gaussianPDFReal,NNReal.coe_mk,NNReal.coe_one,sub_zero,mul_one]
    change (Real.sqrt (2 * Real.pi * p.σ^2))⁻¹ * Real.exp (-x^2/(2*p.σ^2)) = _
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_sq hs.le,
      show -x^2/(2*p.σ^2) = -(x*p.σ⁻¹)^2/2 by simp only [mul_pow,inv_pow,div_eq_mul_inv,mul_inv_rev];ring]
    field_simp
  rw [Parameters.source,cell_integral p.Vpos hab,noise,cell_integral one_ne_zero
    (div_le_div_of_nonneg_right hab hs.le)]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right _ (inv_ne_zero hs.ne'),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (inv_ne_zero hs.ne'),one_mul,div_eq_mul_inv,div_eq_mul_inv]

theorem normalization_error {m : ℝ} (hm : 0 < m) :
    1-noise.real (Ico (-m) m) ≤ 1/m^2 := by
  let s := Ico (-m) m
  have hi : Integrable (fun x : ℝ => x^2) noise := unit_second.1
  have h : ∀ x : ℝ, 1-s.indicator (fun _ => (1:ℝ)) x ≤ x^2/m^2 := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,sub_self]
      positivity
    rw [indicator_of_notMem hx,sub_zero,le_div_iff₀ (by positivity),one_mul]
    have ha : m ≤ |x| := le_of_not_gt (fun hu => hx ⟨(abs_lt.mp hu).1.le,(abs_lt.mp hu).2⟩)
    simpa using pow_le_pow_left₀ hm.le ha 2
  have hu := (integrable_const (μ := noise) (1:ℝ)).indicator
    (show MeasurableSet s from measurableSet_Ico)
  have hh := integral_mono ((integrable_const _).sub hu) (hi.div_const (m^2)) h
  have he : (∫ z : ℝ, z^2 ∂noise) = 1 := unit_second.2
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const _) hu, integral_indicator_const _ (show MeasurableSet s from measurableSet_Ico),
    integral_div,he] at hh
  simpa [s] using hh

theorem norm_one : unitFactor ≤ 1 := by
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

theorem mass_error {a b : ℚ} {n : ℕ} (hn : 0 < n) (hab : a ≤ b) :
    |unitFactor*(area a b n:ℝ)-noise.real (Ico (a:ℝ) (b:ℝ))| ≤ (factor a b:ℝ)/n := by
  rw [mass_shape (by exact_mod_cast hab),← mul_sub,abs_mul,abs_of_pos norm_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) norm_one).trans (area_error hn hab)
end
end Wits.Gaussian.Quad
