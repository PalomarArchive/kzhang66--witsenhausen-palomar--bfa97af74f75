/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11ThirdKernel
public import Wits.Branch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def risk0 (h : ℝ → ℝ) (w y : ℝ) := (w-h y)^2*W w y

theorem zero_eq (hd : Continuous h) (v : ℝ) :
    R h v = unitFactor * ∫ y, risk0 h v y := by
  rw [translated v hd.measurable,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change (v-h y)^2*gaussianPDFReal v 1 y = unitFactor*risk0 h v y
  rw [normalize,show W y v = W v y by unfold W; rw [sub_sq_comm]]
  unfold risk0
  ring

theorem zero_bound {B v w y : ℝ} (hb : 0 ≤ B)
    (hg : ∀ t, |h t| ≤ 2*|t|+B) (hw : |w-v| < 1) :
    ‖risk0 h w y‖ ≤ riskMaj B v y := by
  have ht : (w-h y)^2 ≤ major (|v|+1+B) y := by
    apply major_bound (by positivity)
    have h1 := abs_add_le (w-v) v
    rw [sub_add_cancel] at h1
    linarith [abs_sub w (h y), hg y]
  have ha := (kernel_pair v w y hw).1
  unfold risk0 riskMaj
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wpos _ _).le)]
  exact mul_le_mul (by linarith [sq_nonneg (w-h y)]) ha
    (Wpos _ _).le (by linarith [sq_nonneg (w-h y)])

theorem risk_third {B : ℝ} (hd : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) :
    HasDerivAt (deriv (deriv (R h))) (unitFactor * ∫ y, riskDDD h v y) v := by
  rw [show deriv (deriv (R h)) = fun w => unitFactor * ∫ y, riskDD h w y from
    funext fun w => (risk_second hd hb hg w).deriv]
  apply HasDerivAt.const_mul
  have h1 (w) : Continuous (riskDD h w) := by unfold riskDD W; fun_prop
  have hi := ((riskMaj_int B v).const_mul 6).mono' (h1 v).aestronglyMeasurable
    (.of_forall fun y => riskDD_bound hb hg (by simp))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := riskDD h) (F' := riskDDD h) (bound := fun y => 30*riskMaj B v y)
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1)) (.of_forall fun t => (h1 t).aestronglyMeasurable)
    hi (by apply Continuous.aestronglyMeasurable; unfold riskDDD W; fun_prop)
    (.of_forall fun y t ht => third_bound hb hg (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
    ((riskMaj_int B v).const_mul 30) ?_).2
  refine .of_forall fun y t _ => ?_
  have h2 := (hasDerivAt_id' t).sub_const (h y)
  have h3 := (hasDerivAt_id' t).const_sub y
  have h4 := WD t y
  unfold riskDD riskDDD
  convert ((h4.const_mul 2).fun_add ((h2.const_mul 4).fun_mul (h3.fun_mul h4))).fun_add
    ((h2.fun_pow 2).fun_mul (((h3.fun_pow 2).fun_mul h4).fun_sub h4)) using 1
  ring

def moving (Q : ℕ → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ {k : ℕ → ℕ} {u : ℕ → ℝ} {v : ℝ}, Tendsto k atTop atTop → Tendsto u atTop (𝓝 v) →
    Tendsto (fun n => Q (k n) (u n)) atTop (𝓝 (F v))

def jet (f : (ℝ → ℝ) → ℝ → ℝ → ℝ) (h : ℝ → ℝ) (v : ℝ) :=
  unitFactor * ∫ y, f h v y

theorem moving_jet {d : ℕ → ℝ → ℝ} (f : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hd : ∀ n, Continuous (d n))
    (he : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (h y)))
    (hc : ∀ a : ℝ → ℝ, Continuous a → ∀ w, Continuous (f a w))
    (hj : ∀ (a : ℕ → ℝ → ℝ) (y : ℝ) (u : ℕ → ℝ) (v : ℝ),
      Tendsto (fun n => a n y) atTop (𝓝 (h y)) → Tendsto u atTop (𝓝 v) →
      Tendsto (fun n => f (a n) (u n) y) atTop (𝓝 (f h v y)))
    (hm : ∀ v, ∃ g : ℝ → ℝ, Integrable g ∧ ∀ n w y, |w-v| < 1 → ‖f (d n) w y‖ ≤ g y) :
    moving (fun n => jet f (d n)) (jet f h) := by
  intro k u v hk hu
  obtain ⟨g,hi,hg⟩ := hm v
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence g
    (.of_forall fun n => (hc _ (hd (k n)) _).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [hu.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    exact .of_forall fun y => hg _ _ y (by simpa [Metric.mem_ball,Real.dist_eq] using hn)
  exact .of_forall fun y => hj (fun n => d (k n)) y u v ((he y).comp hk) hu

end Wits.Gaussian.V11
