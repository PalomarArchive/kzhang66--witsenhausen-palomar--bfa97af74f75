/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Coefficients

@[expose] public section
/- Real power series and the clipped logarithmic derivative in (4.3).
   The coefficient array starts at 0, corresponding to j = 1 in the paper. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 700000
def terms (σ : ℝ) (a : Profile) : ℕ → ℝ
| 0 => 1
| j+1 => scale σ * weight (j+1) * a.val j
def series (σ : ℝ) (a : Profile) := FormalMultilinearSeries.ofScalars ℝ (terms σ a)
def P (σ : ℝ) (a : Profile) := (series σ a).sum
def trial (σ : ℝ) (a : Profile) (y : ℝ) := y +
  Uniform.clip (|y|+2*(σ+1)) (deriv (P σ a) y / max (P σ a y) ((1/4)*Real.exp (-y^2-4*(σ+1)^2)))

theorem term_bound (σ : ℝ) (a : Profile) {n : ℕ} (hn : 0 < n) :
    ‖series σ a n‖ ≤ scale σ * weight n := by
  rw [series,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs]
  cases n with
  | zero => omega
  | succ j =>
    have h := mul_pos (scale_pos σ) (weight_pos hn)
    rw [terms,abs_mul,abs_of_pos h]
    exact mul_le_of_le_one_right h.le (a.property _)

theorem series_radius (σ : ℝ) (a : Profile) : (series σ a).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have hm := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (scale σ)
  apply Summable.of_norm_bounded_eventually hm
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨m,h⟩ := exists_nat_gt (4*(r:ℝ))
  filter_upwards [eventually_ge_atTop (m*m),eventually_ge_atTop 1] with n hn hn'
  have hl : (m:ℝ) ≤ (Nat.sqrt n:ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hn
  have hp : 0 < (Nat.sqrt n:ℝ) := by linarith [r.coe_nonneg]
  have ht : 2/(Nat.sqrt n:ℝ)*(r:ℝ) ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖series σ a n‖*(r:ℝ)^n)]
  apply (mul_le_mul_of_nonneg_right (term_bound σ a hn') (by positivity : 0 ≤ (r:ℝ)^n)).trans
  unfold weight
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (scale_pos σ).le

theorem P_analytic (σ : ℝ) (a : Profile) (y : ℝ) : AnalyticAt ℝ (P σ a) y := by
  have hp := (series σ a).hasFPowerSeriesOnBall (by rw [series_radius]; simp)
  exact hp.analyticAt_of_mem (by rw [series_radius]; simp)

theorem P_sum (σ : ℝ) (a : Profile) (y : ℝ) :
    P σ a y = ∑' n, terms σ a n * y^n := by
  unfold P series FormalMultilinearSeries.sum
  exact tsum_congr (fun n => FormalMultilinearSeries.ofScalars_apply_eq _ _ n)

theorem trial_cont (σ : ℝ) (a : Profile) : Continuous (trial σ a) := by
  have hc : Continuous (P σ a) := continuous_iff_continuousAt.mpr fun y =>
    (P_analytic σ a y).continuousAt
  have hd : Continuous (deriv (P σ a)) := continuous_iff_continuousAt.mpr fun y =>
    (P_analytic σ a y).deriv.continuousAt
  have hn (y : ℝ) : max (P σ a y) ((1/4)*Real.exp (-y^2-4*(σ+1)^2)) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'
  unfold trial Uniform.clip
  fun_prop (disch := exact hn)

theorem trial_bound {σ : ℝ} (hs : 0 < σ) (a : Profile) (y : ℝ) :
    |trial σ a y| ≤ 2*|y|+2*(σ+1) := by
  unfold trial
  apply (abs_add_le _ _).trans
  apply (add_le_add_right (Uniform.clip_bd (by positivity : 0 ≤ |y|+2*(σ+1)) _) |y|).trans
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}

theorem represent_P (hi : Integrable (fun u => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) :
    ∃ a : Profile, P σ a = fun y => density μ y / density μ 0 := by
  have hp (j : ℕ) : 0 < scale σ * weight (j+1) := mul_pos (scale_pos σ) (weight_pos (by omega))
  let a : Profile := ⟨fun j => realCoeff μ (j+1) / (scale σ * weight (j+1)), by
    intro j
    rw [abs_div,abs_of_pos (hp j),div_le_one (hp j)]
    exact coefficient_bound μ hi hb (by omega)⟩
  have he : terms σ a = realCoeff μ := by
    funext n
    cases n with
    | zero => exact (unit_coeff μ).symm
    | succ j => exact mul_div_cancel₀ _ (hp j).ne'
  refine ⟨a,?_⟩
  funext y
  rw [P_sum,he]
  exact (real_series μ y).tsum_eq

theorem represent_receiver (hi : Integrable (fun u => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) : ∃ a : Profile, trial σ a = post μ := by
  obtain ⟨a,he⟩ := represent_P hi hb
  refine ⟨a,?_⟩
  funext y
  unfold trial
  rw [he]
  exact recovered_receiver hi hb y
end Wits.Gaussian
