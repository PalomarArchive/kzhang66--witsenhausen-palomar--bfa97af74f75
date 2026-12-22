/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Optimality

@[expose] public section
/- Differentiation of the translated Gaussian risk. No smoothness of the
   clipped receiver is needed. The envelope is uniform on the unit ball. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 1100000

def env (v y : ℝ) := Real.exp ((|v|+1)^2/4) * Real.exp (-(1/8)*y^2)

theorem kernel_pair (v w y : ℝ) (hw : |w-v| < 1) :
    W w y ≤ env v y ∧ |y-w| * W w y ≤ 2 * env v y := by
  have hb : |w| ≤ |v|+1 := by
    have h := abs_add_le (w-v) v
    rw [sub_add_cancel] at h
    linarith
  have hs : w^2 ≤ (|v|+1)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have he : Real.exp ((y-w)^2/4) * W w y ≤ env v y := by
    unfold W env
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (y-2*w)]
  have hx := Real.add_one_le_exp ((y-w)^2/4)
  constructor
  · exact (le_mul_of_one_le_left (Wpos w y).le (by nlinarith [sq_nonneg (y-w)] )).trans he
  · have hu : |y-w| ≤ 2 * Real.exp ((y-w)^2/4) := by
      nlinarith [sq_nonneg (|y-w|-1),sq_abs (y-w)]
    exact (mul_le_mul_of_nonneg_right hu (Wpos w y).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num))

def riskD (h : ℝ → ℝ) (w y : ℝ) :=
  2*(w-h y)*W w y+(w-h y)^2*((y-w)*W w y)
def riskMaj (B v y : ℝ) := (1+3*major (|v|+1+B) y)*env v y

theorem riskMaj_int (B v : ℝ) : Integrable (riskMaj B v) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)
  have h₂ : Integrable (fun y : ℝ => y^2*Real.exp (-(1/8)*y^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  let C := |v|+1+B
  have hh := ((h₂.const_mul (3*(4+2*C))).add
    (h₀.const_mul (1+3*(2*C+C^2)))).const_mul (Real.exp ((|v|+1)^2/4))
  refine hh.congr (.of_forall fun y => ?_)
  simp only [riskMaj,env,major,C,Pi.add_apply]
  ring

theorem riskD_bound {h : ℝ → ℝ} {B v w y : ℝ} (hb : 0 ≤ B)
    (hg : ∀ t, |h t| ≤ 2*|t|+B) (hw : |w-v| < 1) :
    ‖riskD h w y‖ ≤ riskMaj B v y := by
  have ht : (w-h y)^2 ≤ major (|v|+1+B) y := by
    apply major_bound (by positivity)
    have h1 := abs_add_le (w-v) v
    rw [sub_add_cancel] at h1
    linarith [abs_sub w (h y), hg y]
  obtain ⟨ha,hb'⟩ := kernel_pair v w y hw
  have hc : |2*(w-h y)| ≤ 1 + (w-h y)^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [sq_nonneg (|w-h y|-1),sq_abs (w-h y)]
  rw [Real.norm_eq_abs,riskD]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (Wpos w y),abs_mul ((w-h y)^2),abs_of_nonneg (sq_nonneg (w-h y)),
    abs_mul (y-w),abs_of_pos (Wpos w y)]
  have he := (Wpos w y).le.trans ha
  unfold riskMaj
  linarith [mul_le_mul hc ha (Wpos w y).le (by positivity),
    mul_le_mul_of_nonneg_left hb' (sq_nonneg (w-h y)),mul_le_mul_of_nonneg_right ht he]

theorem risk_derivative {h : ℝ → ℝ} {B : ℝ} (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) :
    HasDerivAt (R h) (unitFactor * ∫ y, riskD h v y) v := by
  let f := fun t y : ℝ => (t-h y)^2*W t y
  have hpdf (t y : ℝ) : (t-h y)^2 * gaussianPDFReal t 1 y = unitFactor * f t y := by
    rw [normalize,show W y t = W t y by unfold W; rw [sub_sq_comm]]
    unfold f
    ring
  have he : R h = fun t => unitFactor * ∫ y, f t y := by
    ext t
    rw [translated t hd.measurable,← integral_const_mul]
    exact integral_congr_ae (.of_forall (hpdf t))
  have hi : Integrable (f v) := by
    have hi := translated_int v hd.measurable (R_integrable hd hb hg v)
    simp_rw [hpdf] at hi
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr norm_pos.ne') (f v)).mp hi
  rw [he]
  apply HasDerivAt.const_mul
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := f) (F' := riskD h) (bound := riskMaj B v) (Metric.ball_mem_nhds v (by norm_num : (0:ℝ) < 1))
    (.of_forall fun t => by apply Continuous.aestronglyMeasurable; unfold f W; fun_prop)
    hi (by apply Continuous.aestronglyMeasurable; unfold riskD W; fun_prop)
    (.of_forall fun y t ht => riskD_bound hb hg (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
    (riskMaj_int B v) ?_).2
  refine .of_forall fun y t _ => ?_
  unfold riskD f
  convert ((((hasDerivAt_id' t).sub_const (h y)).pow 2).mul (WD t y)) using 1
  simp only [Pi.pow_apply] <;> ring

theorem risk_smooth {h : ℝ → ℝ} {B : ℝ} (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) : Differentiable ℝ (R h) :=
  fun v => (risk_derivative hd hb hg v).differentiableAt

end Wits.Gaussian
