/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Posterior

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
set_option maxHeartbeats 500000

theorem loss_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (y h : ℝ) :
    Integrable (fun u => (u-h)^2*W y u) μ := by
  simp_rw [show ∀ u, (u-h)^2*W y u = u^2*W y u-2*h*(u*W y u)+h^2*W y u by intro u; ring]
  exact ((Qint μ y).sub ((Mint μ y).const_mul (2*h))).add ((Zint μ y).const_mul (h^2))

theorem jensen_posterior (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    loss μ y y / Z μ y ≤ -2*Real.log (Z μ y) := by
  have hz := Zpos μ y
  have hi := (Zint μ y).const_mul (2*(1+Real.log (Z μ y)))
  have he : (∫ u, (u-y)^2*W y u + 2*(1+Real.log (Z μ y))*W y u ∂μ)
      ≤ ∫ _u : ℝ, 2*Z μ y ∂μ := by
    apply integral_mono ((loss_int μ y y).add hi) (integrable_const _)
    intro u
    have hw := Wpos y u
    have h := Real.log_le_sub_one_of_pos (div_pos hz hw)
    rw [Real.log_div hz.ne' hw.ne',show Real.log (W y u) = -((u-y)^2)/2 by
      unfold W; rw [Real.log_exp]] at h
    have h' := (le_div_iff₀ hw).mp (show Real.log (Z μ y) - -((u-y)^2)/2+1 ≤ Z μ y/W y u by linarith)
    simp only [Pi.add_apply]
    linarith
  rw [integral_add (loss_int μ y y) hi,integral_const_mul,integral_const,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at he
  change loss μ y y + _ * Z μ y ≤ _ at he
  exact (div_le_iff₀ hz).mpr (by linarith)

theorem jensen_prior {y : ℝ} (hi : Integrable (fun u => (u-y)^2) μ) :
    -2*Real.log (Z μ y) ≤ ∫ u, (u-y)^2 ∂μ := by
  have hz := Zpos μ y
  have he : (∫ _u : ℝ, (2-2*Real.log (Z μ y))*Z μ y ∂μ) ≤
      ∫ u, Z μ y*(u-y)^2+2*W y u ∂μ := by
    apply integral_mono (integrable_const _) ((hi.const_mul (Z μ y)).add ((Zint μ y).const_mul 2))
    intro u
    have hw := Wpos y u
    have h := Real.log_le_sub_one_of_pos (div_pos hw hz)
    rw [Real.log_div hw.ne' hz.ne',show Real.log (W y u) = -((u-y)^2)/2 by
      unfold W; rw [Real.log_exp]] at h
    have h' := (le_div_iff₀ hz).mp (show -((u-y)^2)/2 - Real.log (Z μ y) + 1 ≤ W y u / Z μ y by linarith)
    simp only [Pi.add_apply]
    linarith
  rw [integral_add (hi.const_mul (Z μ y)) ((Zint μ y).const_mul 2),
    integral_const_mul,integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at he
  rw [integral_const_mul 2 (W y)] at he
  change _ ≤ _ + 2*Z μ y at he
  apply le_of_mul_le_mul_left _ hz
  linarith

theorem second_moment_shift (hm : Integrable (fun u : ℝ => u) μ)
    (hq : Integrable (fun u => u^2) μ) (y : ℝ) :
    Integrable (fun u => (u-y)^2) μ ∧
    (∫ u, (u-y)^2 ∂μ) = (∫ u, u^2 ∂μ)-2*y*(∫ u, u ∂μ)+y^2 := by
  have hi : Integrable (fun u => u^2-2*y*u) μ := hq.sub (hm.const_mul (2*y))
  simp_rw [show ∀ u : ℝ, (u-y)^2 = u^2-2*y*u+y^2 by intro u; ring]
  refine ⟨hi.add (integrable_const _), ?_⟩
  rw [integral_add hi (integrable_const _),integral_sub hq (hm.const_mul (2*y)),
    integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem prior_bound (hm : Integrable (fun u : ℝ => u) μ)
    (hq : Integrable (fun u => u^2) μ) (y : ℝ) :
    (∫ u, (u-y)^2 ∂μ) ≤ (|y|+Real.sqrt (∫ u, u^2 ∂μ))^2 := by
  let m := ∫ u, u ∂μ
  let q := ∫ u, u^2 ∂μ
  have hq' : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ ∫ u, (u-m)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [(second_moment_shift hm hq m).2] at hv
  change 0 ≤ q-2*m*m+m^2 at hv
  have h : |m| ≤ Real.sqrt q := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt hq']
    linarith
  rw [(second_moment_shift hm hq y).2]
  change q-2*y*m+y^2 ≤ (|y|+Real.sqrt q)^2
  have h' : -(y*m) ≤ |y| * Real.sqrt q := (neg_le_abs (y*m)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg y))
  linarith [sq_abs y, Real.sq_sqrt hq']

/-- Equation (2.5), for any signal law with finite second moment. -/
theorem posterior_bound (hq : Integrable (fun u : ℝ => u^2) μ) (y : ℝ) :
    |post μ y - y|^2 ≤ loss μ y y / Z μ y ∧
    loss μ y y / Z μ y ≤ -2*Real.log (Z μ y) ∧
    -2*Real.log (Z μ y) ≤ (|y|+Real.sqrt (∫ u, u^2 ∂μ))^2 := by
  have hm : Integrable (fun u : ℝ => u) μ := by
    apply (hq.add (integrable_const 1)).mono' continuous_id.aestronglyMeasurable
    refine .of_forall fun u => ?_
    simp only [id_eq,Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs u,sq_nonneg (|u|-1)]
  refine ⟨?_,jensen_posterior μ y,
    (jensen_prior (second_moment_shift hm hq y).1).trans (prior_bound hm hq y)⟩
  rw [sq_abs,le_div_iff₀ (Zpos μ y),projection]
  linarith [loss_nonneg μ y (post μ y)]

theorem derivative_bound (hq : Integrable (fun u : ℝ => u^2) μ) (y : ℝ) :
    0 ≤ deriv (post μ) y ∧ deriv (post μ) y ≤ (|y|+Real.sqrt (∫ u, u^2 ∂μ))^2 := by
  rw [(posterior_variance μ y).deriv]
  refine ⟨div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le,?_⟩
  obtain ⟨_,h,h'⟩ := posterior_bound hq y
  refine le_trans (div_le_div_of_nonneg_right ?_ (Zpos μ y).le) (h.trans h')
  rw [projection μ y y]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Zpos μ y).le)
end Wits.Gaussian
