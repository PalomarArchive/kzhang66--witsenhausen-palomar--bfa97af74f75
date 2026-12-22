/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineCost

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline

def suppMaj (a b x y : ℝ) :=
  unitFactor * (2*(|x|+1+b)^2+2*a^2*y^2) * env x y

theorem supp_integrable (a b x : ℝ) : Integrable (suppMaj a b x) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)
  have h₂ : Integrable (fun y : ℝ => y^2*Real.exp (-(1/8)*y^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  have hh := ((h₂.const_mul (2*a^2)).add
    (h₀.const_mul (2*(|x|+1+b)^2))).const_mul (unitFactor * Real.exp ((|x|+1)^2/4))
  refine hh.congr (.of_forall fun y => ?_)
  simp only [suppMaj,env,Pi.add_apply]
  ring

theorem supp_envelope (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ a*|y|+b) (hw : |z-x| < 1) (y : ℝ) :
    ‖(z-h y)^2*gaussianPDFReal z 1 y‖ ≤ suppMaj a b x y := by
  have hu := norm_pos
  have he : |z-h y| ≤ |x|+1+b+a*|y| := by
    have hh := abs_add_le (z-x) x
    rw [sub_add_cancel] at hh
    linarith only [hw,hh,hg y, abs_sub z (h y)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h1
  have h2 : (z-h y)^2 ≤ 2*(|x|+1+b)^2+2*a^2*y^2 := by
    linarith only [h1,sq_nonneg (|x|+1+b-a*|y|),congrArg (fun v => a^2*v) (sq_abs y)]
  rw [normalize,show W y z = W z y by unfold W;rw [sub_sq_comm],
    Real.norm_eq_abs,abs_of_nonneg (by have := Wpos z y;positivity),suppMaj]
  rw [show (z-h y)^2*(unitFactor*W z y) = unitFactor*(z-h y)^2 * W z y by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hu.le) (kernel_pair x z y hw).1
    (Wpos z y).le (by positivity)

theorem borel_continuity (hm : Measurable h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ a*|y|+b) : Continuous (R h) := by
  rw [show R h = fun z => ∫ y, (z-h y)^2*gaussianPDFReal z 1 y from
    funext fun z => translated z hm,continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := suppMaj a b x)
  · exact .of_forall fun z => (show Measurable (fun y => (z-h y)^2*gaussianPDFReal z 1 y) by
      unfold gaussianPDFReal;fun_prop).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with z hz
    rw [Metric.mem_ball,Real.dist_eq] at hz
    exact .of_forall (supp_envelope hb hg hz)
  · exact supp_integrable a b x
  · filter_upwards with y
    unfold gaussianPDFReal
    fun_prop

theorem row_coercive (hk : 0 < K) (h : ℝ → ℝ) (x q : ℝ) :
    ∃ B : ℝ, ∀ v : ℝ, B ≤ |v| → q ≤ row K (R h) x v := by
  refine ⟨|x|+Real.sqrt (|q|/K),fun v hv => ?_⟩
  have hh := abs_add_le (v-x) x
  rw [sub_add_cancel] at hh
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg (|q|/K))
    (show Real.sqrt (|q|/K) ≤ |v-x| by linarith) 2
  rw [Real.sq_sqrt (by positivity),sq_abs,div_le_iff₀ hk] at he
  unfold row
  linarith [le_abs_self q,R_nn h v]

theorem borel_largest (hk : 0 < K) (hm : Measurable h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ a*|y|+b) :
    ∃ U : ℝ → ℝ, (∀ x, Last K (R h) x (U x)) ∧ Monotone U ∧ Measurable U ∧
      (∀ x, Tendsto U (𝓝[>] x) (𝓝 (U x))) ∧
      {x | ∃ c d, Opt K (R h) x c ∧ Opt K (R h) x d ∧ c < d}.Countable := by
  have hc := borel_continuity hm hb hg
  choose U hU using last_exists hk hc (R_nn h)
  have hu := mono_choice hk fun x => (hU x).1
  exact ⟨U,hU,hu,hu.measurable,right_continuous hk hc hU,ties_countable hk _⟩
end Inline

end Wits.Gaussian.V11
