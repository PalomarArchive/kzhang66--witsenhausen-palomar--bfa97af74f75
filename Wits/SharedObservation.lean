/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Benchmark

@[expose] public section
/- Projection for two receiver laws *evaluated at the very same random
   observation*. The square error is integrated on the product source. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 1000000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S h d : ℝ → ℝ}

def diffSq (S h d : ℝ → ℝ) (w : ℝ × ℝ) := (executed S h w-executed S d w)^2

omit [IsProbabilityMeasure μ] in
theorem diffSq_int (hh : Admissible μ S h) (hd : Admissible μ S d) :
    Integrable (diffSq S h d) (μ.prod noise) := by
  have hs := hh.sig
  have hu := hh.recv
  have hv := hd.recv
  apply ((hh.est.add hd.est).const_mul (2:ℝ)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold diffSq executed; fun_prop)
  filter_upwards with w
  rw [Real.norm_eq_abs,diffSq,abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply,squareErr,executed]
  linarith [sq_nonneg (2*S w.1-h (S w.1+w.2)-d (S w.1+w.2))]

theorem same_observation_density (hh : Admissible μ S h) (hd : Admissible μ S d) :
    (∫ w, diffSq S h d w ∂μ.prod noise) =
      ∫ y, (h y-d y)^2 * density (μ.map S) y := by
  let f := fun x y => (h y-d y)^2 * gaussianPDFReal (S x) 1 y
  have hs := hh.sig
  have hu := hh.recv
  have hv := hd.recv
  have hi : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (((weighted_int hh).add (weighted_int hd)).const_mul (2:ℝ)).mono'
      (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry f gaussianPDFReal; fun_prop)
    filter_upwards with w
    have hp := gaussianPDFReal_nonneg (S w.1) 1 w.2
    simp only [Pi.add_apply,Function.uncurry,f,weighted,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
    linarith [mul_nonneg (sq_nonneg (2*S w.1-h w.2-d w.2)) hp]
  have he (x : ℝ) : (∫ z, diffSq S h d (x,z) ∂noise) = ∫ y, f x y := by
    have hr := translated (S x) (measurable_const.sub (hu.sub hv) :
      Measurable (fun y => S x-(h y-d y)))
    simpa only [Pi.sub_apply,R,sub_sub_cancel,f,diffSq,executed,noise] using hr
  rw [integral_prod _ (diffSq_int hh hd)]
  simp_rw [he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with y
  unfold density f
  rw [integral_const_mul,integral_map hs.aemeasurable
    (show AEStronglyMeasurable (fun u => gaussianPDFReal u 1 y) (μ.map S) by
      apply Continuous.aestronglyMeasurable; unfold gaussianPDFReal; fun_prop)]

theorem shared_projection (hx : Integrable (fun x : ℝ => x^2) μ)
    (hh : Admissible μ S h) (K : ℝ) :
    (∫ w, diffSq S h (post (μ.map S)) w ∂μ.prod noise) =
      J μ K S h - J μ K S (post (μ.map S)) := by
  rw [same_observation_density hh (fitted_admissible hx hh),projection_formula hx hh,add_sub_cancel_left]

theorem shifted_row {x y i u v : ℝ} {R : ℝ → ℝ}
    (ht : Opt 0.04 R y v)
    (hh : row 0.04 R y i - row 0.04 R y v ≤ 4000*|i-v|^2)
    (hd : x ≠ y → |i-u| ≤ 10) :
    row 0.04 R x i-row 0.04 R x u ≤ 4000*|i-v|^2+0.8*|x-y| := by
  have he := exchange 0.04 R x y i u
  by_cases hx : x = y
  · subst y
    rw [sub_self,abs_zero]
    linarith [ht u]
  · have ha := mul_le_mul_of_nonneg_left (hd hx) (abs_nonneg (x-y))
    rw [← abs_mul] at ha
    linarith [ht u,(abs_le.mp ha).1]

end Wits.Gaussian
