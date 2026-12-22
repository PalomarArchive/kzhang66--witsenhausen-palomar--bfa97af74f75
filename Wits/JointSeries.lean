/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Optimality
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
/- Joint continuity of a trial receiver in all its coefficients and
   the observation. This argument uses no oracle for the scores. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 950000

def caps (σ : ℝ) (n : ℕ) := if n = 0 then 1 else scale σ * weight n
def seriesBound (σ M : ℝ) (n : ℕ) := caps σ n * (((n:ℝ)+1)*M^n)

theorem cap_bound (σ : ℝ) (a : Profile) (n : ℕ) : |terms σ a n| ≤ caps σ n := by
  by_cases hn : n = 0
  · simp [caps,hn,terms]
  rw [caps,if_neg hn]
  simpa only [series,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs]
    using term_bound σ a (Nat.pos_of_ne_zero hn)

theorem seriesBound_sum (σ : ℝ) {M : ℝ} (hm : 1 ≤ M) :
    Summable (seriesBound σ M) := by
  have hs : Summable (fun n : ℕ => (n:ℝ)*(1/2:ℝ)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have hg := (hs.add (summable_geometric_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num))).mul_left (scale σ)
  apply Summable.of_norm_bounded_eventually hg
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨m,h⟩ := exists_nat_gt (4*M)
  filter_upwards [eventually_ge_atTop (m*m),eventually_ge_atTop 1] with n hn hn'
  have hl : (m:ℝ) ≤ (Nat.sqrt n:ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hn
  have hp : 0 < (Nat.sqrt n:ℝ) := by linarith
  have ht : 2/(Nat.sqrt n:ℝ)*M ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  have hM : 0 ≤ M := by linarith
  have hw := weight_pos hn'
  have hc := scale_pos σ
  rw [seriesBound,caps,if_neg (by omega : n ≠ 0),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht n) (show 0 ≤ scale σ*((n:ℝ)+1) by positivity)
  rw [mul_pow] at hh
  unfold weight
  linarith

def pd (σ : ℝ) (a : Profile) (n : ℕ) (y : ℝ) := terms σ a n * ((n:ℝ)*y^(n-1))

theorem both_bounds (σ : ℝ) (a : Profile) (n : ℕ) {y M : ℝ}
    (hm : 1 ≤ M) (hy : |y| ≤ M) :
    ‖terms σ a n * y^n‖ ≤ seriesBound σ M n ∧
    ‖pd σ a n y‖ ≤ seriesBound σ M n := by
  have h1 := cap_bound σ a n
  have hc := (abs_nonneg _).trans h1
  have hp : 0 ≤ M := by linarith
  unfold seriesBound pd
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_mul,abs_pow,abs_mul,abs_mul,abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  constructor
  · refine mul_le_mul h1 ?_ (by positivity) hc
    exact (pow_le_pow_left₀ (abs_nonneg _) hy _).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  · refine mul_le_mul h1 (mul_le_mul (by simp) ?_ (by positivity) (by positivity))
      (by positivity) hc
    exact (pow_le_pow_left₀ (abs_nonneg _) hy _).trans (pow_le_pow_right₀ hm (by omega))

theorem P_deriv_series (σ : ℝ) (a : Profile) (y : ℝ) :
    deriv (P σ a) y = ∑' n, pd σ a n y := by
  let M := |y|+1
  have hm : 1 ≤ M := by unfold M; simp
  have h : |y| < M := by unfold M; linarith
  have hi : y ∈ Ioo (-M) M := abs_lt.mp h
  have hs := seriesBound_sum σ hm
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n x => terms σ a n * x^n)
    (g' := pd σ a) hs isOpen_Ioo (convex_Ioo (-M) M).isPreconnected
    (fun n x _ => by simpa only [pd,mul_one] using! (((hasDerivAt_id' x).pow n).const_mul (terms σ a n)))
    (fun n _ hx => (both_bounds σ a n hm (abs_lt.mpr hx).le).2) hi
    (Summable.of_norm_bounded hs fun n => (both_bounds σ a n hm h.le).1) hi
  rw [show P σ a = _ from funext (P_sum σ a)]
  exact hd.deriv

theorem terms_cont (σ : ℝ) (n : ℕ) : Continuous (fun a : Profile => terms σ a n) := by
  cases n with
  | zero => exact continuous_const
  | succ k => exact continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)

theorem series_joint (σ : ℝ) :
    Continuous (fun p : Profile × ℝ => P σ p.1 p.2) ∧
    Continuous (fun p : Profile × ℝ => deriv (P σ p.1) p.2) := by
  simp_rw [P_sum σ, P_deriv_series σ]
  have he (p : Profile × ℝ) :
      {x : Profile × ℝ | |x.2| ≤ |p.2|+1} ∈ 𝓝 p :=
    (continuous_snd.abs.continuousAt.preimage_mem_nhds
      (Iic_mem_nhds (show |p.2| < |p.2|+1 by linarith)))
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro p
    have hm : 1 ≤ |p.2|+1 := by simp
    exact (continuousOn_tsum (f := fun n (q : Profile × ℝ) => terms σ q.1 n * q.2^n)
      (fun n => (((terms_cont σ n).comp continuous_fst).mul (continuous_snd.pow n)).continuousOn)
      (seriesBound_sum σ hm) (fun n q hq => (both_bounds σ q.1 n hm hq).1)).continuousAt (he p)
  · apply continuous_iff_continuousAt.mpr
    intro p
    have hm : 1 ≤ |p.2|+1 := by simp
    exact (continuousOn_tsum (f := fun n (q : Profile × ℝ) => pd σ q.1 n q.2)
      (fun n => (((terms_cont σ n).comp continuous_fst).mul
        (continuous_const.mul (continuous_snd.pow (n-1)))).continuousOn)
      (seriesBound_sum σ hm) (fun n q hq => (both_bounds σ q.1 n hm hq).2)).continuousAt (he p)

theorem trial_joint (σ : ℝ) : Continuous (fun p : Profile × ℝ => trial σ p.1 p.2) := by
  obtain ⟨hc,hd⟩ := series_joint σ
  have hn (p : Profile × ℝ) : max (P σ p.1 p.2)
      ((1/4)*Real.exp (-p.2^2-4*(σ+1)^2)) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'
  unfold trial Uniform.clip
  fun_prop (disch := exact hn)

end Wits.Gaussian
