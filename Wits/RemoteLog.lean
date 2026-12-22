/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteCone

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- The additive normalization constant of the density cancels in all
   differences. The final bounds also cover the normalized density. -/
def logMean (μ : Measure ℝ) (u : ℝ) := ∫ z, Real.log (Z μ (u+z)) ∂noise

theorem centered_integral {v : ℝ≥0} : (∫ z : ℝ, z ∂gaussianReal 0 v) = 0 := by
  have he : (gaussianReal 0 v).map (fun x => (-1:ℝ)*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    norm_num
  have hh := integral_map (μ := gaussianReal 0 v) (measurable_const.mul measurable_id :
    Measurable (fun x : ℝ => (-1:ℝ)*x)).aemeasurable
    (measurable_id.aestronglyMeasurable (f := id))
  erw [he] at hh
  simp only [Pi.mul_apply,id_eq,neg_one_mul] at hh
  rw [integral_neg (f := fun x : ℝ => x)] at hh
  linarith

theorem centered_noise : Integrable (fun z : ℝ => z) noise ∧ (∫ z : ℝ, z ∂noise) = 0 :=
  ⟨((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    unit_second.1).integrable (by norm_num),centered_integral⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem log_int (hq : Integrable (fun u : ℝ => u^2) μ) (u : ℝ) :
    Integrable (fun z => Real.log (Z μ (u+z))) noise := by
  let B := Real.sqrt (∫ t, t^2 ∂μ)
  have hZ : Continuous (Z μ) := continuous_iff_continuousAt.mpr fun y => (Zderiv μ y).continuousAt
  have hm : Integrable (fun z : ℝ => (|u|+B)^2+z^2) noise :=
    (integrable_const _).add unit_second.1
  apply hm.mono' ((hZ.measurable.comp (measurable_const.add measurable_id)).log.aestronglyMeasurable)
  filter_upwards with z
  have hz : Real.log (Z μ (u+z)) ≤ 0 := by
    apply Real.log_nonpos (Zpos _ _).le
    exact (integral_mono (Zint μ _) (integrable_const 1) (Wle _)).trans (by simp)
  change ‖Real.log (Z μ (u+z))‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonpos hz]
  have h := (posterior_bound hq (u+z)).2.2
  have h1 := pow_le_pow_left₀ (add_nonneg (abs_nonneg (u+z)) (Real.sqrt_nonneg _))
    (add_le_add (abs_add_le u z) (le_refl B)) 2
  unfold B at *
  linarith only [h,h1,sq_nonneg (|u|+Real.sqrt (∫ t, t^2 ∂μ)-|z|),sq_abs z]

theorem log_tangent (μ : Measure ℝ) [IsProbabilityMeasure μ] {y z : ℝ} (hy : y ≤ z) :
    Real.log (Z μ y) - Real.log (Z μ z) ≤ (z-y)*(y-post μ y)+(z-y)^2/2 := by
  let f (x : ℝ) := Real.log (Z μ x)+x^2/2
  have hd (x : ℝ) : HasDerivAt f (post μ x) x := by
    have h := ((Zderiv μ x).log (Zpos μ x).ne').add (((hasDerivAt_id' x).pow 2).div_const 2)
    convert h using 1
    have h0 := (Zpos μ x).ne'
    unfold post
    field_simp <;> norm_num <;> ring
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hl : post μ y * (z-y) ≤ f z-f y := by
    apply (convex_Icc y z).mul_sub_le_image_sub_of_le_deriv
      hf.continuous.continuousOn hf.differentiableOn _ y (left_mem_Icc.mpr hy) z (right_mem_Icc.mpr hy) hy
    intro t ht
    rw [(hd t).deriv]
    exact post_mono μ (interior_subset ht).1
  unfold f at hl
  linarith only [hl]
end Wits.Gaussian.Remote
