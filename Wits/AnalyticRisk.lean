/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Conjugate
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 1000000

def cw (f : ℝ → ℝ) (z : ℂ) (y : ℝ) := (f y:ℂ)*complexW z y
def cv (f : ℝ → ℝ) (x : ℝ) := ∫ y, f y*W x y
def weightMaj (v B y : ℝ) := (1+major B y)*env v y

theorem weightMaj_int {B : ℝ} (hb : 0 ≤ B) (v : ℝ) : Integrable (weightMaj v B) := by
  refine (riskMaj_int (B-(|v|+1)) v).mono'
    (by apply Continuous.aestronglyMeasurable;unfold weightMaj major env;fun_prop) ?_
  refine .of_forall fun y => ?_
  have hm : 0 ≤ major B y := by unfold major; positivity
  have he : 0 ≤ env v y := by unfold env;positivity
  rw [Real.norm_eq_abs,weightMaj,riskMaj,add_sub_cancel,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) he

theorem cw_bound {B : ℝ} (hb : 0 ≤ B) {f : ℝ → ℝ} (hf : ∀ y, |f y| ≤ 1+major B y)
    (z w : ℂ) (y : ℝ) (hw : dist w z < 1) :
    ‖cw f w y‖ ≤ Real.exp ((|z.im|+1)^2/2)*weightMaj z.re B y ∧
    ‖(f y : ℂ)*(((y:ℂ)-w)*complexW w y)‖ ≤
      ((2+(|z.im|+1))*Real.exp ((|z.im|+1)^2/2))*weightMaj z.re B y := by
  have hr : |w.re-z.re| < 1 := by
    have h := Complex.abs_re_le_norm (w-z)
    rw [dist_eq_norm] at hw
    rw [Complex.sub_re] at h
    exact h.trans_lt hw
  have hi : |w.im| ≤ |z.im|+1 := by
    have h := Complex.abs_im_le_norm (w-z)
    rw [dist_eq_norm] at hw
    rw [Complex.sub_im] at h
    have h' := abs_add_le (w.im-z.im) z.im
    rw [sub_add_cancel] at h'
    linarith
  have h1 : Real.exp (w.im^2/2) ≤ Real.exp ((|z.im|+1)^2/2) := by
    apply Real.exp_le_exp.mpr
    have e := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at e
    linarith
  have hn : ‖(y:ℂ)-w‖ ≤ |y-w.re|+|w.im| := by
    simpa using Complex.norm_le_abs_re_add_abs_im ((y:ℂ)-w)
  obtain ⟨ha,hc⟩ := kernel_pair z.re w.re y hr
  have hl : ‖(y:ℂ)-w‖ * W w.re y ≤ (2+(|z.im|+1))*env z.re y := by
    linarith [mul_le_mul_of_nonneg_right hn (Wpos w.re y).le,
      mul_le_mul hi ha (Wpos w.re y).le (by positivity)]
  have he := (Wpos w.re y).le.trans ha
  have hm : 0 ≤ major B y := by unfold major; positivity
  constructor
  · rw [cw,norm_mul,Complex.norm_real,Real.norm_eq_abs,complexW_norm,weightMaj]
    exact (mul_le_mul (hf y) (mul_le_mul ha h1 (Real.exp_pos _).le he)
      (mul_nonneg (Wpos _ _).le (Real.exp_pos _).le) (by positivity)).trans_eq (by ring)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,complexW_norm,← mul_assoc ‖_‖,weightMaj]
    exact (mul_le_mul (hf y) (mul_le_mul hl h1 (Real.exp_pos _).le (by positivity))
      (mul_nonneg (mul_nonneg (norm_nonneg _) (Wpos _ _).le) (Real.exp_pos _).le)
      (by positivity)).trans_eq (by ring)

theorem cw_int {B : ℝ} (hb : 0 ≤ B) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ y, |f y| ≤ 1+major B y) (z : ℂ) : Integrable (cw f z) :=
  ((weightMaj_int hb z.re).const_mul (Real.exp ((|z.im|+1)^2/2))).mono'
    (by apply Continuous.aestronglyMeasurable;unfold cw complexW;fun_prop)
    (.of_forall fun y => (cw_bound hb hf z z y (by simp)).1)

theorem cw_entire {B : ℝ} (hb : 0 ≤ B) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ y, |f y| ≤ 1+major B y) :
    Differentiable ℂ (fun z => ∫ y, cw f z y) := by
  intro z
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := cw f) (F' := fun w y => (f y:ℂ)*(((y:ℂ)-w)*complexW w y))
    (Metric.ball_mem_nhds z (show (0:ℝ)<1 by norm_num))
    (.of_forall fun w => (cw_int hb hc hf w).aestronglyMeasurable) (cw_int hb hc hf z)
    (by apply Continuous.aestronglyMeasurable;unfold complexW;fun_prop)
    (.of_forall fun y w hw => (cw_bound hb hf z w y hw).2)
    ((weightMaj_int hb z.re).const_mul _)
    (.of_forall fun y w _ => by
      unfold cw complexW
      apply HasDerivAt.const_mul
      convert (((((hasDerivAt_id' w).const_sub (y:ℂ)).pow 2).neg).div_const 2).cexp using 1
      simp only [Pi.neg_apply, Pi.pow_apply] <;> ring)
  exact h.2.differentiableAt

theorem cv_analytic {B : ℝ} (hb : 0 ≤ B) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ y, |f y| ≤ 1+major B y) (x : ℝ) : AnalyticAt ℝ (cv f) x := by
  let F := fun z => ∫ y, cw f z y
  have h : AnalyticAt ℝ F (Complex.ofRealCLM x) :=
    ((cw_entire hb hc hf).analyticAt (x:ℂ)).restrictScalars
  have he : cv f = Complex.reCLM ∘ F ∘ Complex.ofRealCLM := by
    funext v
    have h0 : F (v:ℂ) = ((cv f v : ℝ):ℂ) := by
      unfold F cv
      rw [← integral_complex_ofReal]
      simp [cw,complexW,W]
    exact (congrArg Complex.re h0).symm
  rw [he]
  exact (Complex.reCLM.analyticAt _).comp (h.comp (Complex.ofRealCLM.analyticAt _))

theorem cv_int {B : ℝ} (hb : 0 ≤ B) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ y, |f y| ≤ 1+major B y) (v : ℝ) :
    Integrable (fun y => f y*W v y) := by
  refine (weightMaj_int hb v).mono' (hc.mul (Wcont v)).aestronglyMeasurable ?_
  refine .of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos _ _)]
  exact mul_le_mul (hf y) (kernel_pair v v y (by simp)).1
    (Wpos _ _).le ((abs_nonneg _).trans (hf _))

theorem risk_analytic {h : ℝ → ℝ} {B : ℝ} (hd : Continuous h)
    (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (x : ℝ) : AnalyticAt ℝ (R h) x := by
  have h0 (y : ℝ) : |(1:ℝ)| ≤ 1+major B y := by
    rw [abs_one];exact le_add_of_nonneg_right (by unfold major;positivity)
  have h1 (y) : |h y| ≤ 1+major B y := by
    nlinarith [sq_nonneg (|h y|-1),sq_abs (h y),major_bound hb (hg y)]
  have h2 (y) : |(h y)^2| ≤ 1+major B y := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith [major_bound hb (hg y)]
  have he : R h = fun v => unitFactor *
      (v^2*cv (fun _ => 1) v-2*v*cv h v+cv (fun y => (h y)^2) v) := by
    funext v
    have hv := (cv_int hb (f := fun _ => 1) continuous_const h0 v).const_mul (v^2)
    have hw := (cv_int hb hd h1 v).const_mul (2*v)
    have hu := cv_int (f := fun y => h y ^ 2) hb (hd.pow 2) h2 v
    rw [translated v hd.measurable]
    have hi : Integrable (fun y => v^2*(1*W v y)-2*v*(h y*W v y)) := hv.sub hw
    dsimp only [cv]
    rw [← integral_const_mul,← integral_const_mul,← integral_sub hv hw,
      ← integral_add hi hu,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [normalize,show W y v = W v y by unfold W; rw [sub_sq_comm]]
    ring
  rw [he]
  exact analyticAt_const.mul ((((analyticAt_id.pow 2).mul
    (cv_analytic hb (f := fun _ => 1) continuous_const h0 x)).sub
    ((analyticAt_const.mul analyticAt_id).mul (cv_analytic hb hd h1 x))).add
      (cv_analytic hb (hd.pow 2) h2 x))
end Wits.Gaussian
