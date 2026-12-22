/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ComputedGrid

@[expose] public section
/- An effective version of the two Gaussian cutoff tests. Widen the
   standard deviation by 2 and integrate a quadratic exactly. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
noncomputable section
set_option maxHeartbeats 1500000

theorem density_tail_bound {v : ℝ≥0} (hv : v ≠ 0) {m : ℕ} {x : ℝ} {i : ℕ}
    (hi : (i:ℝ)*(256*(v:ℝ)) ≤ (m:ℝ)^2) (hx : (m:ℝ)/8 ≤ |x|) :
    gaussianPDFReal 0 v x ≤ 2*gaussianPDFReal 0 (4*v) x*(1/2:ℝ)^i := by
  have hpos : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have h1 := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at h1
  have h2 : (i:ℝ)*Real.log 2 ≤ 3*x^2/(8*(v:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ (i:ℝ)*(v:ℝ) by positivity)
    linarith only [h1,hi,h3,sq_nonneg x]
  have h3 : Real.exp (-x^2/(2*(v:ℝ))) ≤
      Real.exp (-x^2/(2*(4*(v:ℝ)))) * (1/2:ℝ)^i := by
    rw [pow_decay,← Real.exp_add,Real.exp_le_exp,neg_mul]
    linarith only [h2,show -x^2/(2*(v:ℝ)) =
      -x^2/(2*(4*(v:ℝ)))-3*x^2/(8*(v:ℝ)) by ring]
  have h4 : 2*(Real.sqrt (2*Real.pi*(4*(v:ℝ))))⁻¹ =
      (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ := by
    rw [show 2*Real.pi*(4*(v:ℝ)) = (2:ℝ)^2*(2*Real.pi*v) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
    field_simp
  simp only [gaussianPDFReal,sub_zero,NNReal.coe_mul,NNReal.coe_ofNat]
  rw [← mul_assoc 2,h4,mul_assoc _ (Real.exp _) _]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem effective_tail {v : ℝ≥0} (hv : v ≠ 0) {m i : ℕ}
    (hi : (i:ℝ)*(256*(v:ℝ)) ≤ (m:ℝ)^2) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (f : ℝ → ℝ) (hf : ∀ z, 0 ≤ f z) (hz : ∀ z, |z| ≤ (m:ℝ)/8 → f z = 0)
    (hl : ∀ z, f z ≤ A*z^2+B) :
    (∫ z, f z ∂gaussianReal 0 v) ≤ 2*(A*(4*(v:ℝ))+B)*(1/2:ℝ)^i := by
  have hv4 : (4:ℝ≥0)*v ≠ 0 := mul_ne_zero (by norm_num) hv
  obtain ⟨hint,he⟩ := variance hv4
  let g := fun z : ℝ => gaussianPDFReal 0 (4*v) z • (A*z^2+B)
  have hg : (∫ z, g z) = A*(4*(v:ℝ))+B := by
    rw [show (∫ z, g z) = ∫ z, A*z^2+B ∂gaussianReal 0 (4*v) from
      (integral_gaussianReal_eq_integral_smul hv4).symm,
      integral_add (hint.const_mul _) (integrable_const _),integral_const_mul,he]
    simp
  have hint' : Integrable g := by
    by_contra h
    have he' := (integral_undef h).symm.trans hg
    exact (show 0 < A*(4*(v:ℝ))+B by positivity).ne he'
  rw [integral_gaussianReal_eq_integral_smul hv,← hg,← integral_const_mul,← integral_mul_const]
  refine integral_mono_of_nonneg ?_ ((hint'.const_mul 2).mul_const _) ?_
  · filter_upwards with z
    rw [smul_eq_mul]
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (hf z)
  filter_upwards with z
  simp only [g,smul_eq_mul]
  have h0 := gaussianPDFReal_nonneg 0 (4*v) z
  by_cases hu : |z| ≤ (m:ℝ)/8
  · rw [hz _ hu,mul_zero]
    positivity
  exact (mul_le_mul (density_tail_bound hv hi (not_le.mp hu).le) (hl z) (hf z)
    (by positivity)).trans_eq (by ring)
end
end Wits.Gaussian.Quad
