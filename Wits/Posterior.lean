/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalysisBase

@[expose] public section
/- Gaussian observation formulae, Section 2. The kernel omits the common
   normalization 1/√(2π), which cancels from every quotient. μ is the law of U. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 700000

def W (y u : ℝ) := Real.exp (-((u-y)^2)/2)
def Z (μ : Measure ℝ) (y : ℝ) := ∫ u, W y u ∂μ
def M (μ : Measure ℝ) (y : ℝ) := ∫ u, u * W y u ∂μ
def Q (μ : Measure ℝ) (y : ℝ) := ∫ u, u^2 * W y u ∂μ
def post (μ : Measure ℝ) (y : ℝ) := M μ y / Z μ y
def loss (μ : Measure ℝ) (y h : ℝ) := ∫ u, (u-h)^2 * W y u ∂μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Wpos (y u : ℝ) : 0 < W y u := Real.exp_pos _
theorem Wle (y u : ℝ) : W y u ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u-y)])
theorem Wcont (y : ℝ) : Continuous (W y) := by unfold W; fun_prop
theorem WD (y u : ℝ) : HasDerivAt (fun t => W t u) ((u-y)*W y u) y := by
  unfold W
  convert (((((hasDerivAt_id' y).const_sub u).pow 2).neg).div_const 2).exp using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.div_apply] <;> try rfl
  ring

theorem weighted_sq (y u : ℝ) : (u-y)^2 * W y u ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((u-y)^2/2)) (Wpos y u).le
  have he : Real.exp ((u-y)^2/2) * W y u = 1 := by
    unfold W
    rw [← Real.exp_add,show (u-y)^2/2+ -((u-y)^2)/2 = 0 by ring,Real.exp_zero]
  linarith [Wpos y u]

theorem weighted_abs (y u : ℝ) : |u-y| * W y u ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((u-y)^2/2)) (Wpos y u).le
  have he : Real.exp ((u-y)^2/2) * W y u = 1 := by
    unfold W
    rw [← Real.exp_add,show (u-y)^2/2+ -((u-y)^2)/2 = 0 by ring,Real.exp_zero]
  have hl : |u-y| ≤ (u-y)^2/2+1 := by nlinarith [sq_nonneg (|u-y|-1),sq_abs (u-y)]
  exact (mul_le_mul_of_nonneg_right hl (Wpos y u).le).trans (h.trans he.le)

theorem Zint (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) : Integrable (W y) μ := by
  apply (integrable_const (1:ℝ)).mono' (Wcont y).aestronglyMeasurable
  exact .of_forall fun u => by rw [Real.norm_eq_abs, abs_of_pos (Wpos y u)]; exact Wle y u

theorem Zpos (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) : 0 < Z μ y := by
  apply (integral_pos_iff_support_of_nonneg (fun u => (Wpos y u).le) (Zint μ y)).mpr
  rw [show Function.support (W y) = univ by ext u; simp [Function.mem_support,(Wpos y u).ne']]
  simp

theorem Mint (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Integrable (fun u => u * W y u) μ := by
  apply (integrable_const (1+|y|)).mono' (continuous_id.mul (Wcont y)).aestronglyMeasurable
  refine .of_forall fun u => ?_
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos y u)]
  have hu := abs_add_le (u-y) y
  rw [sub_add_cancel] at hu
  simp only [id_eq]
  nlinarith [mul_le_mul_of_nonneg_right hu (Wpos y u).le,weighted_abs y u,
    mul_le_mul_of_nonneg_left (Wle y u) (abs_nonneg y)]

theorem Qint (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Integrable (fun u => u^2 * W y u) μ := by
  apply (integrable_const (4+2*y^2)).mono' ((continuous_id.pow 2).mul (Wcont y)).aestronglyMeasurable
  refine .of_forall fun u => ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wpos y u).le)]
  have h : u^2 ≤ 2*(u-y)^2+2*y^2 := by nlinarith [sq_nonneg (u-2*y)]
  simp only [id_eq]
  nlinarith [mul_le_mul_of_nonneg_right h (Wpos y u).le,weighted_sq y u,
    mul_le_mul_of_nonneg_left (Wle y u) (sq_nonneg y)]

theorem Zderiv (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    HasDerivAt (Z μ) (M μ y - y * Z μ y) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := W) (F' := fun t u => (u-t)*W t u) (bound := fun _ => (1:ℝ))
    (Metric.ball_mem_nhds y (by norm_num : (0:ℝ)<1)) (.of_forall fun t => (Wcont t).aestronglyMeasurable)
    (Zint μ y) (((continuous_id.sub continuous_const).mul (Wcont y)).aestronglyMeasurable)
    (.of_forall fun u t _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos t u)]; exact weighted_abs t u)
    (integrable_const _) (.of_forall (fun u t _ => WD t u))
  have he : (∫ u, (u-y)*W y u ∂μ) = M μ y - y*Z μ y := by
    simp_rw [sub_mul]
    rw [integral_sub (Mint μ y) ((Zint μ y).const_mul y),integral_const_mul]
    rfl
  rw [← he]
  exact h.2

theorem Mderiv (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    HasDerivAt (M μ) (Q μ y - y*M μ y) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t u => u*W t u) (F' := fun t u => u*((u-t)*W t u))
    (bound := fun _ => (3+|y|))
    (Metric.ball_mem_nhds y (by norm_num : (0:ℝ)<1)) (.of_forall fun t => (Mint μ t).aestronglyMeasurable)
    (Mint μ y) (by apply Continuous.aestronglyMeasurable; unfold W; fun_prop)
    (by
      refine .of_forall fun u t ht => ?_
      rw [Metric.mem_ball,Real.dist_eq] at ht
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Wpos t u)]
      have hu : |u| ≤ |u-t| + (|y|+1) := by
        have h₁ := abs_add_le (u-t) t
        have h₂ := abs_add_le (t-y) y
        rw [sub_add_cancel] at h₁ h₂
        linarith
      have h₁ := mul_le_mul_of_nonneg_right hu
        (mul_nonneg (abs_nonneg (u-t)) (Wpos t u).le)
      have h₂ := mul_le_mul_of_nonneg_left (weighted_abs t u)
        (show 0 ≤ |y|+1 by positivity)
      have h₃ := weighted_sq t u
      rw [← sq_abs] at h₃
      change _ ≤ 3+|y|
      linarith)
    (integrable_const _) (.of_forall (fun u t _ => (WD t u).const_mul u))
  have he : (∫ u, u*((u-y)*W y u) ∂μ) = Q μ y - y*M μ y := by
    simp_rw [show ∀ u, u*((u-y)*W y u) = u^2*W y u-y*(u*W y u) by intro u; ring]
    rw [integral_sub (Qint μ y) ((Mint μ y).const_mul y),integral_const_mul]
    rfl
  rw [← he]
  exact h.2

theorem loss_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (y h : ℝ) :
    loss μ y h = Q μ y - 2*h*M μ y + h^2*Z μ y := by
  unfold loss
  simp_rw [show ∀ u, (u-h)^2*W y u = u^2*W y u-2*h*(u*W y u)+h^2*W y u by intro u; ring]
  rw [integral_add (f := fun u => u^2*W y u - 2*h*(u*W y u)) ((Qint μ y).sub ((Mint μ y).const_mul (2*h))) ((Zint μ y).const_mul (h^2)),
    integral_sub (Qint μ y) ((Mint μ y).const_mul (2*h)),integral_const_mul,integral_const_mul]
  rfl

theorem projection (μ : Measure ℝ) [IsProbabilityMeasure μ] (y h : ℝ) :
    loss μ y h = loss μ y (post μ y) + (h-post μ y)^2*Z μ y := by
  have hz := (Zpos μ y).ne'
  rw [loss_eq,loss_eq]
  unfold post
  field_simp
  ring

theorem score (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    post μ y = y + deriv (Z μ) y / Z μ y := by
  rw [(Zderiv μ y).deriv]
  have hz := (Zpos μ y).ne'
  unfold post
  field_simp <;> ring

theorem posterior_variance (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    HasDerivAt (post μ) (loss μ y (post μ y) / Z μ y) y := by
  have hz := (Zpos μ y).ne'
  convert (Mderiv μ y).div (Zderiv μ y) hz using 1
  · rfl
  rw [loss_eq]
  unfold post
  field_simp
  ring

theorem loss_nonneg (μ : Measure ℝ) (y h : ℝ) : 0 ≤ loss μ y h :=
  integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Wpos y u).le

theorem post_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (post μ) := by
  apply monotone_of_deriv_nonneg (fun y => (posterior_variance μ y).differentiableAt)
  intro y
  rw [(posterior_variance μ y).deriv]
  exact div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le

end Wits.Gaussian
