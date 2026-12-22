/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ActionLimits

@[expose] public section
/- The second risk derivative is obtained by differentiating the Gaussian
   kernel. The bound is uniform in the decoder and in a unit neighborhood. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 850000

def riskDD (h : ℝ → ℝ) (w y : ℝ) :=
  2*W w y + 4*(w-h y)*((y-w)*W w y) + (w-h y)^2*((y-w)^2*W w y-W w y)

theorem kernel_second (v w y : ℝ) (hw : |w-v| < 1) :
    (y-w)^2 * W w y ≤ 4 * env v y := by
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
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((y-w)^2/4)) (Wpos w y).le,Wpos w y]

theorem riskDD_bound {h : ℝ → ℝ} {B v w y : ℝ} (hb : 0 ≤ B)
    (hg : ∀ t, |h t| ≤ 2*|t|+B) (hw : |w-v| < 1) :
    ‖riskDD h w y‖ ≤ 6 * riskMaj B v y := by
  have ht : (w-h y)^2 ≤ major (|v|+1+B) y := by
    apply major_bound (by positivity)
    have h1 := abs_add_le (w-v) v
    rw [sub_add_cancel] at h1
    linarith [abs_sub w (h y), hg y]
  obtain ⟨ha,hb'⟩ := kernel_pair v w y hw
  have he := (Wpos w y).le.trans ha
  have hv : |(y-w)^2*W w y-W w y| ≤ 5*env v y := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wpos w y).le),abs_of_pos (Wpos _ _)]
    linarith [kernel_second v w y hw]
  have hc : |4*(w-h y)| ≤ 2+2*(w-h y)^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith [sq_nonneg (|w-h y|-1),sq_abs (w-h y)]
  rw [Real.norm_eq_abs,riskDD]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Wpos w y).le),
    abs_mul (4*(w-h y)),abs_mul (y-w),abs_of_pos (Wpos w y),
    abs_mul ((w-h y)^2),abs_of_nonneg (sq_nonneg (w-h y))]
  unfold riskMaj
  linarith [mul_le_mul hc hb' (mul_nonneg (abs_nonneg _) (Wpos w y).le) (by positivity),
    mul_le_mul_of_nonneg_left hv (sq_nonneg (w-h y)),mul_le_mul_of_nonneg_right ht he,
    mul_nonneg (sq_nonneg (w-h y)) he]

theorem risk_second {h : ℝ → ℝ} {B : ℝ} (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) :
    HasDerivAt (deriv (R h)) (unitFactor * ∫ y, riskDD h v y) v := by
  rw [show deriv (R h) = fun w => unitFactor * ∫ y, riskD h w y from
    funext fun w => (risk_derivative hd hb hg w).deriv]
  apply HasDerivAt.const_mul
  have h1 (w) : Continuous (riskD h w) := by unfold riskD W; fun_prop
  have hi := (riskMaj_int B v).mono' (h1 v).aestronglyMeasurable
    (.of_forall fun y => riskD_bound hb hg (by simp))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := riskD h) (F' := riskDD h) (bound := fun y => 6*riskMaj B v y)
    (Metric.ball_mem_nhds v (by norm_num : (0:ℝ)<1)) (.of_forall fun t => (h1 t).aestronglyMeasurable)
    hi (by apply Continuous.aestronglyMeasurable; unfold riskDD W; fun_prop)
    (.of_forall fun y t ht => riskDD_bound hb hg (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
    ((riskMaj_int B v).const_mul 6) ?_).2
  refine .of_forall fun y t _ => ?_
  have hd₁ := (hasDerivAt_id' t).sub_const (h y)
  have hd₂ := (hasDerivAt_id' t).const_sub y
  unfold riskD riskDD
  convert ((hd₁.const_mul 2).mul (WD t y)).add ((hd₁.pow 2).mul (hd₂.mul (WD t y))) using 1
  simp only [Pi.pow_apply, Pi.mul_apply] <;> ring

namespace Parameters
variable (p : Parameters)

theorem kernel_joint (f : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hc : Continuous (fun z : (Bits × ℝ) × ℝ => f (p.d z.1.1) z.1.2 z.2))
    (hb : ∀ v : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧ ∀ s w y, |w-v| < 1 →
      ‖f (p.d s) w y‖ ≤ g y) :
    Continuous (fun z : Bits × ℝ => unitFactor * ∫ y, f (p.d z.1) z.2 y) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨g,hi,hh⟩ := hb z.2
  refine continuousAt_of_dominated (μ := volume)
    (F := fun q : Bits × ℝ => f (p.d q.1) q.2)
    (.of_forall fun q => (hc.comp ((show Continuous (fun _ : ℝ => q) from
      continuous_const).prodMk continuous_id)).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [(continuous_snd.continuousAt (x := z)).preimage_mem_nhds
      (Metric.ball_mem_nhds z.2 (by norm_num : (0:ℝ)<1))] with q hq
    exact .of_forall fun y => hh q.1 q.2 y (by simpa [Metric.mem_ball,Real.dist_eq] using hq)
  · exact .of_forall fun y => (hc.comp (continuous_id.prodMk
      (show Continuous (fun _ : Bits × ℝ => y) from continuous_const))).continuousAt

theorem risk_jets :
    Continuous (fun z : Bits × ℝ => deriv (R (p.d z.1)) z.2) ∧
    Continuous (fun z : Bits × ℝ => deriv (deriv (R (p.d z.1))) z.2) := by
  let B := 2*(p.σ+1)
  have hb : 0 ≤ B := by have := p.hs; unfold B;positivity
  have hg (s : Bits) (y : ℝ) : |p.d s y| ≤ 2*|y|+B := trial_bound p.hs _ _
  have hd (s : Bits) : Continuous (p.d s) := trial_cont _ _
  have hd' : Continuous (fun z : (Bits × ℝ) × ℝ => p.d z.1.1 z.2) :=
    p.d_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h₁ (s : Bits) (y : ℝ) := (risk_derivative (hd s) hb (hg s) y).deriv
  have h₂ (s : Bits) (y : ℝ) := (risk_second (hd s) hb (hg s) y).deriv
  constructor
  · simp_rw [h₁]
    apply p.kernel_joint riskD
    · unfold riskD W; fun_prop
    · exact fun v => ⟨_, riskMaj_int B v,fun s _ _ h => riskD_bound hb (hg s) h⟩
  · simp_rw [h₂]
    apply p.kernel_joint riskDD
    · unfold riskDD W;fun_prop
    · exact fun v => ⟨_, (riskMaj_int B v).const_mul 6,fun s _ _ h => riskDD_bound hb (hg s) h⟩
end Parameters
end Wits.Gaussian
