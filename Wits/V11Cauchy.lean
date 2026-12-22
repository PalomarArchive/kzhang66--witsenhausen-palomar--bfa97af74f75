/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11PrimitiveBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open scoped NNReal ENNReal
variable {f : ℂ → ℂ}

def circleCoeffs (f : ℂ → ℂ) := cauchyPowerSeries f 0 1

theorem full_series (hf : Differentiable ℂ f) :
    HasFPowerSeriesOnBall f (circleCoeffs f) 0 ⊤ := by
  simpa [circleCoeffs] using hf.hasFPowerSeriesOnBall 0 (show (0:ℝ≥0) < 1 by norm_num)

theorem cauchy_estimate (hf : Differentiable ℂ f) {r C : ℝ} (hr : 0 < r)
    (hc : ∀ z, ‖z‖ = r → ‖f z‖ ≤ C) (j : ℕ) :
    ‖(circleCoeffs f).coeff j‖ * r^j ≤ C := by
  let ρ : ℝ≥0 := ⟨r,hr.le⟩
  have hr' : 0 < ρ := hr
  have hpoint (θ : ℝ) : ‖f (circleMap 0 r θ)‖ ≤ C := hc _ (by simp [hr.le])
  have hcont : Continuous (fun θ => ‖f (circleMap 0 r θ)‖) :=
    (hf.continuous.comp (continuous_circleMap 0 r)).norm
  have hav : (2*Real.pi)⁻¹ * (∫ θ : ℝ in (0)..2*Real.pi, ‖f (circleMap 0 r θ)‖) ≤ C := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => C)
      (show (0:ℝ) ≤ 2*Real.pi by positivity)
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun θ _ => hpoint θ)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
    rwa [inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)]
  have he : circleCoeffs f = cauchyPowerSeries f 0 r :=
    (full_series hf).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hf.hasFPowerSeriesOnBall 0 hr').hasFPowerSeriesAt
  have ho : ‖(circleCoeffs f).coeff j‖ ≤ ‖circleCoeffs f j‖ := by
    have hh := (circleCoeffs f j).le_opNorm (fun _ => (1:ℂ))
    simp only [norm_one,Finset.prod_const_one,mul_one] at hh
    exact hh
  apply (le_div_iff₀ (pow_pos hr j)).mp
  apply ho.trans
  rw [he]
  refine (norm_cauchyPowerSeries_le f 0 r j).trans
    ((mul_le_mul_of_nonneg_right hav (by positivity : 0 ≤ |r|⁻¹^j)).trans_eq ?_)
  rw [abs_of_pos hr,inv_pow,div_eq_mul_inv]

theorem finite_series (hf : Differentiable ℂ f) (hg : polynomialGrowth f) :
    ∃ (N : ℕ) (a : ℕ → ℝ), ∀ x : ℝ, (f x).re = ∑ j ∈ Finset.range N, a j*x^j := by
  obtain ⟨N,M,R,_,hr,h⟩ := hg
  have he (j : ℕ) (hj : N < j) : (circleCoeffs f).coeff j = 0 := by
    apply norm_eq_zero.mp
    refine le_antisymm (small_degree (b := R) (d := M) ?_) (norm_nonneg _)
    intro r hr'
    have h1 := hr.trans hr'
    have hp := lt_of_lt_of_le zero_lt_one h1
    apply le_of_mul_le_mul_right _ (pow_pos hp N)
    rw [mul_assoc,← pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (show N+1 ≤ j from hj)) (norm_nonneg _))
    exact cauchy_estimate hf hp (fun z hz => by rw [← hz];exact h z (hz.symm ▸ hr')) _
  refine ⟨N+1,fun j => ((circleCoeffs f).coeff j).re,?_⟩
  intro x
  have h1 := (full_series hf).hasSum (y := (x:ℂ)) (by simp)
  simp only [zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at h1
  have h2 : HasSum (fun j => ((circleCoeffs f).coeff j).re*x^j) (f x).re := by
    simpa [← Complex.ofReal_pow,Complex.mul_re,mul_comm] using Complex.hasSum_re h1
  refine h2.unique (hasSum_sum_of_ne_finset_zero ?_)
  intro j hj
  rw [Finset.mem_range] at hj
  rw [he j (by omega)]
  simp

end Wits.Gaussian.V11
