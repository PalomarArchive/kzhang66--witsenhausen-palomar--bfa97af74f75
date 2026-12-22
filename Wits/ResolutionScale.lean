/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionWeighted

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
def ratio (x : ℝ) := s*((bell x)^2/unitFactor^2)
theorem unit_pdf (f : ℝ → ℝ) :
    (Integrable f noise ↔ Integrable (fun x => f x*bell x)) ∧
    (∫ x, f x ∂noise) = (∫ x, f x*bell x) := by
  constructor
  · rw [noise,gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul,bell,mul_comm]
  rw [noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul,bell,mul_comm]
theorem density_cube (x : ℝ) : ratio x*bell x = s*bell (s*x) := by
  unfold ratio
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_pow s,s_sq]
  have he : Real.exp (-(3*x^2/2)) = (Real.exp (-(x^2/2)))^3 := by
    rw [← Real.exp_nat_mul];norm_num;ring_nf
  rw [he]
  have := norm_pos
  field_simp
theorem rescale {f : ℝ → ℝ} (hi : Integrable f noise) :
    Integrable (fun x => f (s*x)*ratio x) noise ∧ (∫ x, f (s*x)*ratio x ∂noise) = ∫ x, f x ∂noise := by
  have hh := (unit_pdf f).1.mp hi
  have he : (fun x => f (s*x)*ratio x*bell x) = fun x => s*(f (s*x)*bell (s*x)) := by
    ext x;rw [mul_assoc,density_cube];ring
  rw [(unit_pdf _).1, (unit_pdf (fun x => f (s*x)*ratio x)).2,
    (unit_pdf f).2,he,integral_const_mul,
    Measure.integral_comp_mul_left (fun t => f t *bell t) s,smul_eq_mul,
    abs_of_pos (inv_pos.mpr sp),mul_inv_cancel_left₀ sp.ne']
  exact ⟨((integrable_comp_mul_left_iff (fun t => f t*bell t) sp.ne').mpr hh).const_mul _,rfl⟩

variable {p : Parameters} {T U : ℝ → ℝ} {x : ℝ} {N i : ℕ}
theorem point_cap (ht : T ∈ p.canonical) (hi : i < N) (hx : x ∈ cell N i)
    (hu : U (p.σ*(s*x)) = T (p.σ*(s*anchor N i))) :
    loss p T U (s*x)*ratio x ≤ (3/unitFactor^2*span p T N i)*
      coverDist N i (N*F (anchor N i)-i) x := by
  have hr : 0 ≤ ratio x := by
    have := sp;unfold ratio;positivity
  have hb := bell_pos x
  have hs := sp
  have hd := (distance hi hx).trans (cover_bound hi (anchored hi) hx)
  have hl := coord_local ht hi hx
  have he := mul_le_mul hd hl (by positivity) ((by positivity : 0 ≤ |x-anchor N i| *bell x).trans hd)
  apply le_trans (mul_le_mul_of_nonneg_right (loss_bound ht hu) hr)
  rw [←mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr)
  rw [abs_mul,abs_mul,abs_of_pos sp]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3/unitFactor^2))
    (le_of_eq (by ring)))
  apply le_of_eq
  unfold ratio
  have h := norm_pos
  field_simp
  ring_nf
  rw [s_sq]
  ring

end Wits.Gaussian.Resolution
