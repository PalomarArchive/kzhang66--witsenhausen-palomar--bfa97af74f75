/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Entire

@[expose] public section
/- We can take the circle of integer radius floor(sqrt j) directly. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 650000

def expansion (μ : Measure ℝ) := cauchyPowerSeries (normalZ μ) 0 1
def realCoeff (μ : Measure ℝ) (n : ℕ) := ((expansion μ).coeff n).re
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem expansion_full : HasFPowerSeriesOnBall (normalZ μ) (expansion μ) 0 ⊤ := by
  simpa [expansion] using (normal_entire μ).hasFPowerSeriesOnBall 0 (show (0:ℝ≥0) < 1 by norm_num)

theorem unit_coeff : realCoeff μ 0 = 1 := by
  have e : (expansion μ).coeff 0 = normalZ μ 0 := (expansion_full μ).coeff_zero _
  rw [realCoeff,e,normal_zero,Complex.one_re]

theorem real_series (y : ℝ) :
    HasSum (fun n => realCoeff μ n * y^n) (density μ y/density μ 0) := by
  have h := (expansion_full μ).hasSum (y := (y:ℂ)) (by simp)
  simp only [zero_add,normal_real,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at h
  simpa [realCoeff, ← Complex.ofReal_pow, Complex.mul_re, mul_comm] using Complex.hasSum_re h

theorem integer_circle {j : ℕ} (r : ℝ) (hr : r^2 ≤ j) {z : ℂ} (hz : ‖z‖ = r) :
    Real.exp (z.im^2/2) ≤ (2:ℝ)^j := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
  rw [sq_abs,hz] at hb
  have hc : Real.exp (1/2) ≤ 2 := by
    simpa using (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans
      (by norm_num : (1:ℝ)/(1-1/2) ≤ 2)
  calc
    _ ≤ Real.exp (j*(1/2:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (1/2)^j := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hc _

theorem coefficient_bound {σ : ℝ} (hi : Integrable (fun u => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) {j : ℕ} (hj : 0 < j) :
    |realCoeff μ j| ≤ scale σ * weight j := by
  let r : ℝ≥0 := Nat.sqrt j
  have hr : 0 < r := by unfold r; exact_mod_cast Nat.sqrt_pos.mpr hj
  have hreal : 0 < (r:ℝ) := by exact_mod_cast hr
  have hsq : (r:ℝ)^2 ≤ j := by
    unfold r
    rw [sq]
    exact_mod_cast Nat.sqrt_le j
  let f := normalZ μ
  let C := scale σ * (2:ℝ)^j
  have hpoint (θ : ℝ) : ‖f (circleMap 0 r θ)‖ ≤ C := by
    have he : ‖circleMap 0 r θ‖ = (r:ℝ) := by
      simp [hreal.le]
    exact (normal_bound μ hi hb _).trans
      (mul_le_mul_of_nonneg_left (integer_circle r hsq he) (scale_pos σ).le)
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
  simp [C,weight,r,div_eq_mul_inv,mul_pow,mul_assoc]
end Wits.Gaussian
