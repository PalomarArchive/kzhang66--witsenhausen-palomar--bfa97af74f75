/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Cauchy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem low_degree (a : ℕ → ℝ) (N : ℕ) (hc : 0 ≤ c)
    (hg : ∀ t : ℝ, 1 ≤ t → |∑ i ∈ Finset.range N, a i*t^i| ≤ c * t^2) :
    ∃ u v w : ℝ, ∀ t : ℝ, (∑ i ∈ Finset.range N, a i*t^i) = u+v*t+w*t^2 := by
  induction N with
  | zero => exact ⟨0,0,0,fun _ => by simp⟩
  | succ n ih =>
    rcases lt_or_ge n 3 with hn|hn
    · interval_cases n
      · exact ⟨a 0,0,0,fun _ => by simp⟩
      · exact ⟨a 0,a 1,0,fun _ => by simp [Finset.sum_range_succ]⟩
      exact ⟨a 0,a 1,a 2,fun _ => by simp [Finset.sum_range_succ]⟩
    have hz : a n = 0 := by
      apply abs_eq_zero.mp
      refine le_antisymm (small_degree (b := 1) (d := c+∑ i ∈ Finset.range n, |a i|) ?_)
        (abs_nonneg _)
      intro t ht
      have hp : 0 < t := zero_lt_one.trans_le ht
      let S := ∑ i ∈ Finset.range n, a i*t^i
      have h1 := hg t ht
      rw [Finset.sum_range_succ] at h1
      have h2 : |a n| * t^n ≤ c*t^2 + |S| := by
        have h3 := abs_sub (S+a n*t^n) S
        rw [add_sub_cancel_left,abs_mul,abs_pow,abs_of_pos hp] at h3
        exact h3.trans (add_le_add h1 le_rfl)
      have h4 : |S| * t ≤ (∑ i ∈ Finset.range n, |a i|) * t^n := by
        apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp.le)
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul,abs_pow,abs_of_pos hp,mul_assoc,← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Finset.mem_range.mp hi)) (abs_nonneg _)
      apply le_of_mul_le_mul_right _ (pow_pos hp n)
      have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hn) hc
      linarith only [h4,h5,mul_le_mul_of_nonneg_right h2 hp.le]
    simp only [Finset.sum_range_succ _ n,hz,zero_mul,add_zero] at hg ⊢
    exact ih hg

theorem real_quadratic {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hd : polynomialGrowth (deriv f)) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 1 ≤ t → |(f t).re| ≤ c*t^2) :
    ∃ u v w : ℝ, ∀ t : ℝ, (f t).re = u+v*t+w*t^2 := by
  obtain ⟨N,a,he⟩ := finite_series hf (derivative_to_growth hf hd)
  simp_rw [he] at h ⊢
  exact low_degree a N hc h

theorem primitive_bound (hk : 0 < K) (hd : Continuous h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) :
    ∃ c ≥ 0, ∀ t : ℝ, 1 ≤ t → |(primitive K h t).re| ≤ c*t^2 := by
  have he := (extend_inverse K hd hb hg).2.2.1
  refine ⟨1/2+(2*K)⁻¹*(18+2*(2+b)^2),by positivity,?_⟩
  intro t ht
  rw [he,Complex.ofReal_re]
  have h0 : 0 ≤ R h t := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg (by positivity)]
  have h1 := one_le_pow₀ (n := 2) ht
  have h2 : R h t ≤ (18+2*(2+b)^2)*t^2 := by
    linarith [risk_quad hb hg t,le_mul_of_one_le_right (sq_nonneg (2+b)) h1]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2*K)⁻¹ by positivity)]

end Wits.Gaussian.V11
