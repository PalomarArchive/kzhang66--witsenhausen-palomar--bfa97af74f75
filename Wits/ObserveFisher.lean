/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveStein

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

theorem dist_nn (μ ν : Measure ℝ) : 0 ≤ distance μ ν :=
  integral_nonneg fun _ => mul_nonneg (by unfold size;positivity) (abs_nonneg _)
theorem cap_one (B : ℝ) : 1 ≤ cap B := by unfold cap;linarith [sq_nonneg B]

theorem mass_sum (h : prior μ B) (g : prior ν B) :
    Integrable (fun y => size y*|density μ y-density ν y|) ∧ distance μ ν ≤ 6+4*B^2 := by
  have hb (y : ℝ) : size y * |density μ y-density ν y| ≤
      size y*density μ y + size y*density ν y := by
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_pos (density_pos μ y),abs_of_pos (density_pos ν y)] using abs_sub (density μ y) (density ν y))
      (by unfold size;positivity)
  obtain ⟨hi,he⟩ := mass_int h
  obtain ⟨hj,hf⟩ := mass_int g
  have hw : Integrable (fun y => size y * |density μ y-density ν y|) := by
    apply (hi.add hj).mono'
    · apply Continuous.aestronglyMeasurable
      have h1 := dct μ;have h2 := dct ν;unfold size;fun_prop
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by unfold size;positivity) (abs_nonneg _))]
    exact hb _
  refine ⟨hw,le_trans (integral_mono hw (hi.add hj) hb) ?_⟩
  simp only [Pi.add_apply,integral_add hi hj]
  linarith

theorem fisher_identity (h : prior μ B) (g : prior ν B) :
    (∫ y, (post ν y-post μ y)^2*density μ y) +
      (∫ y, (post μ y-post ν y)^2*density ν y) =
      ∫ y, (density μ y-density ν y)*(L ν y-L μ y) := by
  rw [stein h g,stein g h,←integral_add (lit h g) (lit g h)]
  exact integral_congr_ae (.of_forall fun y => by ring)

theorem fisher_bound (h : prior μ B) (g : prior ν B) :
    (∫ y, (post ν y-post μ y)^2*density μ y) ≤ cap B * distance μ ν := by
  have hn : 0 ≤ (∫ y, (post μ y-post ν y)^2*density ν y) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (density_pos _ _).le
  apply le_trans (le_add_of_nonneg_right hn)
  rw [stein h g,stein g h,←integral_add (lit h g) (lit g h),distance,←integral_const_mul]
  apply integral_mono ((lit h g).add (lit g h)) ((mass_sum h g).1.const_mul _)
  intro y
  simp only [Pi.add_apply]
  rw [show (L ν y-L μ y)*density μ y+(L μ y-L ν y)*density ν y =
      (L ν y-L μ y)*(density μ y-density ν y) by ring,←mul_assoc]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (L_delta h g y) (abs_nonneg _)

end Wits.Gaussian.Observe
