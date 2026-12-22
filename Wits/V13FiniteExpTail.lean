/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideNormalize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Transfer
theorem density_constant : unitFactor < 1/2 := by
  have h := normal_box.2
  norm_num [prec,cHigh] at h
  linarith

theorem small_tail (ha : 0 ≤ a) :
    a*bell a + TableBound.Q a ≤ Real.exp (-(a^2/4)) := by
  have hx : a*unitFactor+1/2 ≤ Real.exp (a^2/4) := by
    have he := Real.add_one_le_exp (a^2/4)
    nlinarith only [he,sq_nonneg (a-1),mul_le_mul_of_nonneg_left density_constant.le ha]
  have hy := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(a^2/2))).le
  rw [← Real.exp_add,show a^2/4 + -(a^2/2) = -(a^2/4) by ring] at hy
  rw [bell_eq,Quad.shape]
  linarith only [hy,Resolution.tail_half ha]

theorem over_meas (a : ℝ) : Measurable (over a) := by
  have hm : Measurable (outside a) := (measurable_id.pow_const 2).indicator measurableSet_Ici
  exact measurable_const.mul (hm.add (hm.comp measurable_neg))

def removed (p : Parameters) (b x : ℝ) := (p.σ^2/4)*over (b/p.σ) (x/p.σ)

theorem removed_int (p : Parameters) (hb : 0 ≤ b) :
    Integrable (removed p b) p.source ∧
    (∫ x, removed p b x ∂p.source) ≤ 2*p.σ^2*Real.exp (-(b^2/(4*p.σ^2))) := by
  have hp := p.hs
  have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
  have hg : Measurable (removed p b) :=
    measurable_const.mul ((over_meas _).comp (measurable_id.div_const _))
  rw [← rescaled p,integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
      integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp only [Function.comp_def,removed,mul_div_cancel_left₀ _ hp.ne']
  refine ⟨(over_int _).1.const_mul _,?_⟩
  rw [integral_const_mul,(over_int _).2,decodeLoss]
  have h := small_tail (div_nonneg hb hp.le)
  rw [div_pow,show b^2 / p.σ^2 / 4 = b^2/(4*p.σ^2) by field_simp;try left;ring] at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p.σ)]
end Wits.Gaussian.V13.Fin
