/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralCurvature

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
variable {h : ℝ → ℝ} {B : ℝ}
def mean (h : ℝ → ℝ) (v : ℝ) := ∫ z, h (v+z) ∂noise

theorem mean_dom (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) {v w : ℝ}
    (hw : |w-v| < 1) (y : ℝ) :
    ‖h y*W w y‖ ≤ 2*riskMaj B v y ∧
    ‖h y*((y-w)*W w y)‖ ≤ 2*riskMaj B v y := by
  have hm : (h y)^2 ≤ major (|v|+1+B) y :=
    major_bound (by positivity) (by linarith [hg y,abs_nonneg v])
  have ha : |h y| ≤ 1+3*major (|v|+1+B) y := by
    nlinarith [sq_nonneg (|h y|-1),sq_abs (h y),sq_nonneg (h y)]
  obtain ⟨h1,h2⟩ := kernel_pair v w y hw
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
    abs_of_pos (Wpos w y),riskMaj]
  have hp : 0 ≤ 1+3*major (|v|+1+B) y := le_trans (abs_nonneg _) ha
  constructor
  · exact (mul_le_mul ha h1 (Wpos _ _).le hp).trans
      (le_mul_of_one_le_left (mul_nonneg hp ((Wpos w y).le.trans h1)) (by norm_num))
  · exact (mul_le_mul ha h2 (by have := Wpos w y;positivity) hp).trans (by exact le_of_eq (by ring))

theorem mean_deriv (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) :
    Integrable (fun z => h (v+z)) noise ∧
    Integrable (fun z => h (v+z)*z) noise ∧
    HasDerivAt (mean h) (∫ z, h (v+z)*z ∂noise) v := by
  let f := fun t y : ℝ => h y * W t y
  let f' := fun t y : ℝ => h y * ((y-t)*W t y)
  have hpdf (t y : ℝ) : h y * gaussianPDFReal t 1 y = unitFactor * f t y := by
    rw [normalize,show W y t = W t y by unfold W; rw [sub_sq_comm]]
    unfold f;ring
  have hpdf' (t y : ℝ) : h y*(y-t) * gaussianPDFReal t 1 y = unitFactor * f' t y := by
    rw [normalize,show W y t = W t y by unfold W; rw [sub_sq_comm]]
    unfold f';ring
  have hi : Integrable (f v) := by
    apply ((riskMaj_int B v).const_mul 2).mono'
      (by apply Continuous.aestronglyMeasurable;unfold f W;fun_prop)
    exact .of_forall fun y => (mean_dom hb hg (by simp) y).1
  have hi' : Integrable (f' v) := by
    apply ((riskMaj_int B v).const_mul 2).mono'
      (by apply Continuous.aestronglyMeasurable;unfold f' W;fun_prop)
    exact .of_forall fun y => (mean_dom hb hg (by simp) y).2
  have hg' : Measurable (fun y => h y*(y-v)) := by fun_prop
  have hn := Transfer.shift_iff v hg'
  have hn' := Transfer.shift v hg'
  simp only [add_sub_cancel_left,hpdf',integral_const_mul] at hn hn'
  have he : mean h = fun t => unitFactor * ∫ y, f t y := by
    ext t
    rw [mean,Transfer.shift t hd.measurable,← integral_const_mul]
    exact integral_congr_ae (.of_forall (hpdf t))
  refine ⟨?_,hn.mpr (hi'.const_mul _),?_⟩
  · rw [Transfer.shift_iff v hd.measurable]
    simp_rw [hpdf]
    exact hi.const_mul _
  rw [he,hn']
  apply HasDerivAt.const_mul
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := f) (F' := f') (bound := fun y => 2*riskMaj B v y) (Metric.ball_mem_nhds v (by norm_num : (0:ℝ) < 1))
    (.of_forall fun t => by apply Continuous.aestronglyMeasurable; unfold f W; fun_prop)
    hi hi'.aestronglyMeasurable
    (.of_forall fun y t ht => (mean_dom hb hg (by simpa [Metric.mem_ball,Real.dist_eq] using ht) y).2)
    ((riskMaj_int B v).const_mul 2) ?_).2
  exact .of_forall fun y t _ => (WD t y).const_mul (h y)

end Wits.Gaussian.Central
