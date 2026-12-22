/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Wits.RiskModel

@[expose] public section
/- Variance of the source and noise, and the conditional risk in (2.3).
   The second moment is obtained by differentiating the Gaussian integral. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 900000

theorem gauss_second {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x^2 * Real.exp (-b*x^2)) = Real.sqrt (Real.pi/b)/(2*b) := by
  have hd : Integrable (fun x : ℝ => x^2 * Real.exp (-(b/2)*x^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < b/2)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x : ℝ => Real.exp (-t*x^2))
    (F' := fun t x : ℝ => -(x^2 * Real.exp (-t*x^2))) (x₀ := b)
    (Metric.ball_mem_nhds b (show 0 < b/2 by positivity))
    (.of_forall (fun _ => by apply Continuous.aestronglyMeasurable; fun_prop))
    (integrable_exp_neg_mul_sq hb)
    (by apply Continuous.aestronglyMeasurable; fun_prop)
    (.of_forall fun x t ht => by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0 ≤ x^2 * Real.exp (-t*x^2))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp ht).1]) (sq_nonneg x)))
    hd
    (.of_forall fun x t _ => by
      convert (((hasDerivAt_id' t).neg.mul_const (x^2)).exp) using 1
      simp only [Pi.neg_apply] <;> ring)
  have he := h.2
  simp_rw [integral_gaussian,integral_neg] at he
  have hs := ((hasDerivAt_const b Real.pi).div (hasDerivAt_id' b) hb.ne').sqrt (show Real.pi / b ≠ 0 by positivity)
  have eq := he.unique hs
  simp only [id_eq, zero_mul, sub_zero,mul_one,zero_sub,neg_div,neg_inj] at eq
  rw [eq]
  have hpi : 0 < Real.pi/b := by positivity
  have hr : 0 < Real.sqrt (Real.pi/b) := by positivity
  have hq := Real.sq_sqrt hpi.le
  generalize Real.sqrt (Real.pi/b) = r at hr hq ⊢
  field_simp
  nlinarith [(eq_div_iff hb.ne').mp hq]

theorem variance {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) ∧
      (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = (v:ℝ) := by
  have hpos : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have he : (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = (v:ℝ) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    have e (x : ℝ) : gaussianPDFReal 0 v x • x^2 = (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ *
        (x^2 * Real.exp (-(1/(2*(v:ℝ)))*x^2)) := by
      rw [smul_eq_mul,gaussianPDFReal,sub_zero,
        show -x^2/(2*(v:ℝ)) = -(1/(2*(v:ℝ)))*x^2 by ring]
      ring
    simp_rw [e]
    rw [integral_const_mul,gauss_second (by positivity),
      show Real.pi/(1/(2*(v:ℝ))) = 2*Real.pi*(v:ℝ) by field_simp <;> ring]
    have hp : 0 < Real.sqrt (2*Real.pi*(v:ℝ)) := by positivity
    field_simp
  refine ⟨?_,he⟩
  by_contra h
  exact hpos.ne ((integral_undef h).symm.trans he)

def R (d : ℝ → ℝ) (v : ℝ) := ∫ z, (v-d (v+z))^2 ∂gaussianReal 0 1

theorem R_nn (d : ℝ → ℝ) (v : ℝ) : 0 ≤ R d v := integral_nonneg fun _ => sq_nonneg _

theorem unit_second : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) ∧
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  simpa using variance (v := 1) one_ne_zero

def major (c z : ℝ) := (4+2*c)*z^2+(2*c+c^2)

theorem major_bound {c t z : ℝ} (hc : 0 ≤ c) (h : |t| ≤ 2*|z| + c) : t^2 ≤ major c z := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  apply hs.trans
  unfold major
  nlinarith [mul_nonneg hc (sq_nonneg (|z|-1)),congrArg (fun u => c*u) (sq_abs z),sq_abs z]

theorem major_integrable (c : ℝ) : Integrable (major c) (gaussianReal 0 1) :=
  (unit_second.1.const_mul _).add (integrable_const _)

theorem major_mean (c : ℝ) : (∫ z, major c z ∂gaussianReal 0 1) = (2+c)^2 := by
  unfold major
  rw [integral_add (unit_second.1.const_mul _) (integrable_const _),integral_const_mul,
    unit_second.2,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  ring

variable {B : ℝ} {d : ℝ → ℝ}

theorem R_zero (hb : 0 ≤ B) (hg : ∀ y, |d y| ≤ 2*|y|+B) :
    R d 0 ≤ (2+B)^2 := by
  rw [← major_mean]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable B) ?_
  refine .of_forall fun z => ?_
  simp only [zero_add,zero_sub,neg_sq]
  exact major_bound hb (hg z)

theorem risk_envelope (hb : 0 ≤ B) (hg : ∀ y, |d y| ≤ 2*|y|+B)
    (v w z : ℝ) (h : |v-w| < 1) : ‖(v-d (v+z))^2‖ ≤ major (3*(|w|+1)+B) z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply major_bound (by positivity)
  have hu := abs_add_le (v-w) w
  rw [sub_add_cancel] at hu
  linarith [abs_sub v (d (v+z)),hg (v+z),abs_add_le v z]

theorem R_integrable (hd : Continuous d) (hb : 0 ≤ B) (hg : ∀ y, |d y| ≤ 2*|y|+B)
    (v : ℝ) : Integrable (fun z => (v-d (v+z))^2) (gaussianReal 0 1) := by
  refine (major_integrable (3*(|v|+1)+B)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
    (.of_forall fun z => risk_envelope hb hg v v z (by simp))

theorem R_cont (hd : Continuous d) (hb : 0 ≤ B) (hg : ∀ y, |d y| ≤ 2*|y|+B) :
    Continuous (R d) := by
  rw [continuous_iff_continuousAt]
  intro w
  refine continuousAt_of_dominated (F := fun v z : ℝ => (v-d (v+z))^2)
    (.of_forall fun v => (R_integrable hd hb hg v).aestronglyMeasurable)
    ?_ (major_integrable (3*(|w|+1)+B)) (.of_forall fun _ => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0:ℝ)<1)] with v hv
  rw [Metric.mem_ball,Real.dist_eq] at hv
  exact .of_forall fun z => risk_envelope hb hg v w z hv

theorem post_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (post μ) :=
  continuous_iff_continuousAt.mpr fun y => (posterior_variance μ y).continuousAt

theorem post_growth {μ : Measure ℝ} [IsProbabilityMeasure μ] (hi : Integrable (fun u => u^2) μ)
    (y : ℝ) : |post μ y| ≤ 2*|y|+Real.sqrt (∫ u, u^2 ∂μ) := by
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi y
  have h4 := le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)
  have h5 := abs_add_le (post μ y-y) y
  rw [sub_add_cancel] at h5
  linarith

theorem posterior_risk_cont {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun u => u^2) μ) : Continuous (R (post μ)) :=
  R_cont (post_cont μ) (Real.sqrt_nonneg _) (post_growth hi)

theorem posterior_selector {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun u => u^2) μ) {K : ℝ} (hk : 0 < K) :
    ∃ T : ℝ → ℝ, Measurable T ∧ (∀ x, Last K (R (post μ)) x (T x)) ∧
      (∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))) := by
  obtain ⟨T,hm,ht⟩ := exists_measurable_best hk (posterior_risk_cont hi) (R_nn _)
  exact ⟨T,hm,ht,right_continuous hk (posterior_risk_cont hi) ht⟩

end Wits.Gaussian
