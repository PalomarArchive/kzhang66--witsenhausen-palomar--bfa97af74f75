/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionRates

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
theorem log_up : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem log_log_small :
    Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp log_up

theorem equal_order (p : Parameters) :
    Tendsto (fun n : ℕ => Real.log (lossEq p n)/Real.log n) atTop (𝓝 (-1)) := by
  have h1 := (log_up.const_div_atTop (Real.log (low p))).sub (log_log_small.const_mul 2)
  have h2 := (log_up.const_div_atTop (Real.log (high p))).add (log_log_small.const_mul 2)
  have hl := h1.sub_const 1
  have hu := h2.sub_const 1
  norm_num at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 2,log_up.eventually (eventually_ge_atTop 1)] with n hn ht
    have hp : 0 < Real.log n := by linarith
    have hc := low_pos p
    have hh := Real.log_le_log (by positivity) (rate_bounds p hn ht).1
    rw [Real.log_div hc.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hh
    push_cast at hh
    apply le_trans _ (div_le_div_of_nonneg_right hh hp.le)
    apply le_of_eq;field_simp;ring
  filter_upwards [eventually_ge_atTop 2,log_up.eventually (eventually_ge_atTop 1)] with n hn ht
  have hp : 0 < Real.log n := by linarith
  have hc := low_pos p
  have hh := Real.log_le_log (lt_of_lt_of_le (by positivity) (rate_bounds p hn ht).1)
    (rate_bounds p hn ht).2
  have h3 := high_pos p
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul h3.ne' (by positivity),
    Real.log_pow] at hh
  norm_num at hh
  apply (div_le_div_of_nonneg_right hh hp.le).trans
  apply le_of_eq;field_simp

theorem ratio_diverges (p : Parameters) :
    Tendsto (fun n : ℕ => lossEq p n/(p.JN n-p.optimum)) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  let C := 96*p.k^2*p.σ^2
  have hs : Tendsto (fun n : ℕ => (Real.log n)^2/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2
      one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := hs.const_mul (max 0 A * C)
  rw [mul_zero] at hm
  filter_upwards [eventually_ge_atTop 2,log_up.eventually (eventually_ge_atTop 1),
    hm.eventually_lt_const (low_pos p)] with n hn ht he
  have hn' : 1 ≤ n := by omega
  have hp : 0 < Real.log n := by linarith
  have hh : 0 < p.JN n-p.optimum := sub_pos.mpr (p.JN_strict hn')
  rw [le_div_iff₀ hh]
  refine le_trans (mul_le_mul (le_max_right 0 A) (eq_finite_upper p hn').le hh.le
    (le_max_left _ _)) (le_trans ?_ (rate_bounds p hn ht).1)
  change max 0 A*(C/(n:ℝ)^2) ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ he.le
  apply le_of_eq;field_simp

theorem proposition_5_2 (p : Parameters) :
    (∀ n : ℕ, 2 ≤ n → ∃ z, 0 ≤ z ∧ z ≤ edge n ∧ TableBound.Q z = 1/(n:ℝ) ∧
        Real.exp (-3/2)*p.k^2*p.σ^2/(36*n*(1+z)^2*(1+(13+196*p.σ^2*(1+z)^2)/p.k^2))
          ≤ equalBest p n-p.optimum ∧
        equalBest p n-p.optimum ≤ 4*p.k^2*p.σ^2/n*(edge n+1+(edge n)⁻¹)) ∧
    Tendsto (fun n : ℕ => Real.log (equalBest p n-p.optimum)/Real.log n) atTop (𝓝 (-1)) ∧
    Tendsto (fun n : ℕ => (equalBest p n-p.optimum)/(p.JN n-p.optimum)) atTop atTop := by
  refine ⟨?_,equal_order p,ratio_diverges p⟩
  intro n hn
  obtain ⟨z,hz,he,hq⟩ := quantile hn
  exact ⟨z,hz,he,hq,lower_equal p hn hz hq,upper_equal p hn⟩

end Wits.Gaussian.Resolution
