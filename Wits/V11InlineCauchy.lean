/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineTrial

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
open scoped NNReal
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}

theorem exp_half (j : ℕ) : Real.exp ((j:ℝ)/2) ≤ (2:ℝ)^j := by
  have h : Real.exp (1/2) ≤ 2 := by
    have he := Real.exp_one_lt_d9
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add] at he
    nlinarith
  rw [show (j:ℝ)/2 = j*(1/2:ℝ) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h j

theorem root_radius {j : ℕ} (hj : 0 < j) :
    (Real.exp 1/(j:ℝ))^((j:ℝ)/2) = Real.exp ((j:ℝ)/2)*(Real.sqrt j)⁻¹^j ∧
    (Real.exp 1/(j:ℝ))^((j:ℝ)/2) ≤ weight j := by
  have he : (Real.exp 1/(j:ℝ))^((j:ℝ)/2) = Real.exp ((j:ℝ)/2)*(Real.sqrt j)⁻¹^j := by
    rw [Real.div_rpow (by positivity) (by positivity),←Real.exp_mul,one_mul,div_eq_mul_inv,
      inv_pow, Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
    ring_nf
  refine ⟨he,?_⟩
  have hr : (0:ℝ) < Nat.sqrt j := by exact_mod_cast Nat.sqrt_pos.mpr hj
  have hs : (Nat.sqrt j:ℝ) ≤ Real.sqrt j := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le j
  rw [he,weight,div_eq_mul_inv (2:ℝ),mul_pow]
  exact mul_le_mul (exp_half _) (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hs) _) (by positivity) (by positivity)

theorem cauchy_sqrt (hi : Integrable (fun u => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) {j : ℕ} (hj : 0 < j) :
    |realCoeff μ j| ≤ scale σ * (Real.exp 1/(j:ℝ))^((j:ℝ)/2) ∧
    scale σ * (Real.exp 1/(j:ℝ))^((j:ℝ)/2) ≤ scale σ * weight j := by
  refine ⟨?_,mul_le_mul_of_nonneg_left (root_radius hj).2 (scale_pos _).le⟩
  let r : ℝ≥0 := ⟨Real.sqrt j,Real.sqrt_nonneg _⟩
  have hreal : 0 < (r:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := hreal
  have hsq : (r:ℝ)^2 = j := Real.sq_sqrt (by positivity)
  let f := normalZ μ
  let C := scale σ * Real.exp (j/2)
  have hpoint (θ : ℝ) : ‖f (circleMap 0 r θ)‖ ≤ C := by
    have he : ‖circleMap 0 r θ‖ = (r:ℝ) := by simp [hreal.le]
    have hm := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (circleMap 0 r θ)) 2
    rw [sq_abs,he,hsq] at hm
    exact (normal_bound μ hi hb _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (scale_pos σ).le)
  have hcont : Continuous (fun θ => ‖f (circleMap 0 r θ)‖) :=
    ((normal_entire μ).continuous.comp (continuous_circleMap 0 r)).norm
  have hav : (2*Real.pi)⁻¹ * (∫ θ : ℝ in (0)..2*Real.pi, ‖f (circleMap 0 r θ)‖) ≤ C := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => C) (show (0:ℝ) ≤ 2*Real.pi by positivity)
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun θ _ => hpoint θ)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
    rwa [inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)]
  have he : expansion μ = cauchyPowerSeries f 0 r :=
    (expansion_full μ).hasFPowerSeriesAt.eq_formalMultilinearSeries
      ((normal_entire μ).hasFPowerSeriesOnBall 0 hr).hasFPowerSeriesAt
  have ho : ‖(expansion μ).coeff j‖ ≤ ‖expansion μ j‖ := by
    have hh := (expansion μ j).le_opNorm (fun _ => (1:ℂ))
    simp only [norm_one, Finset.prod_const_one,mul_one] at hh
    exact hh
  apply (Complex.abs_re_le_norm _).trans (ho.trans ?_)
  rw [he]
  refine (norm_cauchyPowerSeries_le f 0 r j).trans
    ((mul_le_mul_of_nonneg_right hav (by positivity : 0 ≤ |(r:ℝ)|⁻¹^j)).trans_eq ?_)
  rw [abs_of_pos hreal]
  rw [(root_radius hj).1]
  exact mul_assoc _ _ _
end Inline

end Wits.Gaussian.V11
