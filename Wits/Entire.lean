/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Projection
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section
/- Complex extension of the unnormalized Gaussian convolution. -/
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 800000
def complexW (z : ℂ) (u : ℝ) := Complex.exp (-((u:ℂ)-z)^2/2)
def complexZ (μ : Measure ℝ) (z : ℂ) := ∫ u, complexW z u ∂μ
def normalZ (μ : Measure ℝ) (z : ℂ) := complexZ μ z / (Z μ 0:ℂ)

theorem complexW_norm (z : ℂ) (u : ℝ) :
    ‖complexW z u‖ = W z.re u * Real.exp (z.im^2/2) := by
  rw [complexW,Complex.norm_exp,W,← Real.exp_add]
  congr 1
  simp [pow_two,Complex.div_re]
  ring

theorem complexW_bound (z : ℂ) (u : ℝ) : ‖complexW z u‖ ≤ Real.exp (z.im^2/2) := by
  rw [complexW_norm]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Wle _ _)

theorem complexD_bound (z w : ℂ) (u : ℝ) (hw : dist w z < 1) :
    ‖((u:ℂ)-w)*complexW w u‖ ≤ (2+|z.im|) * Real.exp ((|z.im|+1)^2/2) := by
  have hi : |w.im| ≤ |z.im|+1 := by
    have hu := Complex.abs_im_le_norm (w-z)
    rw [dist_eq_norm] at hw
    rw [Complex.sub_im] at hu
    have hv := abs_add_le (w.im-z.im) z.im
    rw [sub_add_cancel] at hv
    linarith
  have hl : ‖(u:ℂ)-w‖ ≤ |u-w.re|+|w.im| := by
    simpa using Complex.norm_le_abs_re_add_abs_im ((u:ℂ)-w)
  rw [norm_mul,complexW_norm,← mul_assoc]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · nlinarith [weighted_abs w.re u,mul_le_mul_of_nonneg_right hl (Wpos w.re u).le,
      mul_le_mul_of_nonneg_left (Wle w.re u) (abs_nonneg w.im)]
  · apply Real.exp_le_exp.mpr
    have e := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at e
    linarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem complexZ_entire : Differentiable ℂ (complexZ μ) := by
  intro z
  have hc (w : ℂ) : Continuous (complexW w) := by unfold complexW; fun_prop
  have hi : Integrable (complexW z) μ :=
    (integrable_const (Real.exp (z.im^2/2))).mono' (hc z).aestronglyMeasurable
      (.of_forall (complexW_bound z))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := complexW) (F' := fun w u => ((u:ℂ)-w)*complexW w u)
    (Metric.ball_mem_nhds z (show (0:ℝ) < 1 by norm_num))
    (.of_forall fun w => (hc w).aestronglyMeasurable) hi
    (by apply Continuous.aestronglyMeasurable; unfold complexW; fun_prop)
    (.of_forall fun u w hw => complexD_bound z w u hw)
    (integrable_const _)
    (.of_forall fun u w _ => by
      unfold complexW
      convert (((((hasDerivAt_id' w).const_sub (u:ℂ)).pow 2).neg).div_const 2).cexp using 1
      simp only [Pi.neg_apply, Pi.pow_apply] <;> ring)
  exact hh.2.differentiableAt

theorem normal_entire : Differentiable ℂ (normalZ μ) := (complexZ_entire μ).div_const _

omit [IsProbabilityMeasure μ] in
theorem complexZ_real (y : ℝ) : complexZ μ (y:ℂ) = (Z μ y : ℂ) := by
  unfold complexZ Z
  rw [← integral_complex_ofReal]
  simp [complexW,W]

omit [IsProbabilityMeasure μ] in
theorem normal_real (y : ℝ) :
    normalZ μ (y:ℂ) = ((density μ y / density μ 0 : ℝ) : ℂ) := by
  rw [normalZ,complexZ_real,density_eq,density_eq,
    mul_div_mul_left _ _ norm_pos.ne',Complex.ofReal_div]

theorem normal_zero : normalZ μ 0 = 1 := by
  simpa [(density_pos μ 0).ne'] using normal_real μ 0

def scale (σ : ℝ) := 4*Real.exp (2*σ^2)
def weight (j : ℕ) := (2 / (Nat.sqrt j : ℝ))^j

theorem scale_pos (σ : ℝ) : 0 < scale σ := by unfold scale; positivity

theorem weight_pos {j : ℕ} (hj : 0 < j) : 0 < weight j := by
  have hs := Nat.sqrt_pos.mpr hj
  unfold weight
  positivity

theorem normal_bound {σ : ℝ} (hi : Integrable (fun u => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) (z : ℂ) :
    ‖normalZ μ z‖ ≤ scale σ * Real.exp (z.im^2/2) := by
  have h0 := prior_lower hi hb 0
  rw [abs_zero,zero_add,show -((2*σ)^2)/2 = -(2*σ^2) by ring,Real.exp_neg] at h0
  have hz : (Z μ 0)⁻¹ ≤ Real.exp (2*σ^2) := (inv_le_inv₀ (Zpos μ 0) (by positivity)).mpr h0 |>.trans_eq (inv_inv _)
  have he : ‖complexZ μ z‖ ≤ Real.exp (z.im^2/2) := by
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using! norm_integral_le_of_norm_le_const
      (μ := μ) (.of_forall (complexW_bound z))
  rw [normalZ,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Zpos μ 0),div_eq_mul_inv,mul_comm]
  exact mul_le_mul (hz.trans (by unfold scale; linarith [Real.exp_pos (2*σ^2)]))
    he (norm_nonneg _) (scale_pos σ).le
end Wits.Gaussian
