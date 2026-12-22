/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralResponse
public import Wits.RemoteLog

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
variable {h : ℝ → ℝ} {B : ℝ}

theorem mean_error (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) : (v-mean h v)^2 ≤ R h v := by
  have hi := (mean_deriv hd hb hg v).1
  have hr := R_integrable hd hb hg v
  let t := v-mean h v
  have he : (∫ z, 2*t*(v-h (v+z))-t^2 ∂noise) ≤ R h v := by
    apply integral_mono ((((integrable_const v).sub hi).const_mul (2*t)).sub
      (integrable_const (t^2))) hr
    intro z
    simp only [Pi.sub_apply]
    linarith only [sq_nonneg (v-h (v+z)-t)]
  have hi2 : Integrable (fun z => v-h (v+z)) noise := (integrable_const v).sub hi
  rw [integral_sub (hi2.const_mul (2*t)) (integrable_const (t^2)),
    integral_const_mul,integral_sub (integrable_const v) hi,integral_const,integral_const] at he
  simp only [t,mean] at he ⊢
  simp at he
  linarith

theorem mean_tangent (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v t : ℝ) :
    2*t*deriv (mean h) v ≤ t^2 + R h v := by
  obtain ⟨_,hi,he⟩ := mean_deriv hd hb hg v
  have hr := R_integrable hd hb hg v
  have hu : Integrable (fun z : ℝ => z^2) noise := unit_second.1
  have hz := Remote.centered_noise.1
  have h1 : (∫ z, 2*t*(h (v+z)*z) ∂noise) ≤
      ∫ z, t^2*z^2+(v-h (v+z))^2+2*t*v*z ∂noise := by
    apply integral_mono (hi.const_mul (2*t)) (((hu.const_mul (t^2)).add hr).add (hz.const_mul _))
    intro z
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (t*z+v-h (v+z))]
  have hu2 : Integrable (fun z => t^2*z^2+(v-h (v+z))^2) noise := (hu.const_mul _).add hr
  rw [integral_const_mul,integral_add hu2 (hz.const_mul (2*t*v)),
    integral_add (hu.const_mul _) hr,integral_const_mul,integral_const_mul,
    Remote.centered_noise.2,show (∫ z : ℝ, z^2 ∂noise) = 1 from unit_second.2] at h1
  rw [he.deriv]
  change _ ≤ t^2 + (∫ z, (v-h (v+z))^2 ∂noise)
  linarith

theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (a v : ℝ) :
    HasDerivAt (fun u => ∫ x in a..u, f x) (f v) v :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem mean_step (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) {a b : ℝ} (hab : a < b) :
    (mean h b-mean h a)^2 ≤ (b-a)*(∫ x in a..b, R h x) := by
  let t := (mean h b-mean h a)/(b-a)
  let f := fun y => t^2*y+(∫ x in a..y, R h x)-2*t*mean h y
  have hf (y) : HasDerivAt f (t^2 + R h y - 2*t*deriv (mean h) y) y := by
    have hh := (((hasDerivAt_id' y).const_mul (t^2)).add
      (primitive (risk_smooth hd hb hg).continuous a y)).sub
      ((mean_deriv hd hb hg y).2.2.differentiableAt.hasDerivAt.const_mul (2*t))
    rw [mul_one] at hh
    exact hh
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt)
    intro y
    rw [(hf y).deriv]
    exact sub_nonneg.mpr (mean_tangent hd hb hg y t)
  have h1 := hm hab.le
  simp only [f,intervalIntegral.integral_same,add_zero] at h1
  have he : t*(b-a) = mean h b-mean h a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have h2 : t^2*(b-a) ≤ ∫ x in a..b, R h x := by
    linarith only [h1,congrArg (fun x => t*x) he]
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab.le)]

theorem response (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) {a b : ℝ} (hab : a < b) :
    b-a-2*Real.sqrt ((R h a+R h b)/2) ≤ Real.sqrt ((b-a)*(∫ x in a..b, R h x)) := by
  have hv := mean_step hd hb hg hab
  have hh : mean h b-mean h a ≤ Real.sqrt ((b-a)*(∫ x in a..b, R h x)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hv)
  have h1 : b-mean h b+(mean h a-a) ≤ 2*Real.sqrt ((R h a+R h b)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by have := R_nn h a;have := R_nn h b;positivity)]
    linarith only [mean_error hd hb hg a,mean_error hd hb hg b,
      sq_nonneg (b-mean h b-(mean h a-a))]
  linarith

end Wits.Gaussian.Central
