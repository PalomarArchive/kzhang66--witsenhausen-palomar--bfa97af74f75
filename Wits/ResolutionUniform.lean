/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionEqual

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {N i : ℕ}

theorem F_left (c : ℝ) : (∫ x in Iio c, F x ∂noise) = (F c)^2/2 := by
  have he (x : ℝ) : HasDerivAt (fun t => (F t)^2/2) (F x*bell x) x := by
    convert ((F_deriv x).pow 2).div_const 2 using 1
    ring
  have hi : Integrable (fun z => F z*bell z) := by
    have hf : Integrable bell := by have hsimpa := normal_int 0; simp only [pow_zero,one_mul] at hsimpa; exact hsimpa
    apply hf.mono' (cont_F.measurable.fun_mul (show Measurable bell by unfold bell gaussianPDFReal;fun_prop)).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (F_range z).1 (bell_pos z))]
    exact mul_le_of_le_one_left (bell_pos z).le (F_range z).2.le
  have hl : Tendsto F atBot (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Real.exp (-((-x)^2/2))*(1/2)) atBot (𝓝 0) := by
      have hh : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
      simpa [Function.comp_def] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hh.comp tendsto_neg_atBot_atTop)).mul_const (1/2:ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun x => (F_range x).1.le)
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact (show F x = TableBound.Q (-x) by rw [← F_flip,neg_neg]).le.trans (tail_half (neg_nonneg.mpr hx))
  have hf := integral_Iic_of_hasDerivAt_of_tendsto' (a := c) (fun x _ => he x)
    hi.integrableOn ((hl.pow 2).div_const 2)
  norm_num at hf
  rw [← integral_indicator measurableSet_Iio,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← hf,integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Iio c <;> simp [hz,bell,mul_comm]

theorem F_integrable : Integrable F noise := by
  apply (integrable_const (1:ℝ)).mono' cont_F.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (F_range z).1]
  exact (F_range z).2.le

theorem F_avg : (∫ x, F x ∂noise) = 1/2 := by
  have h := Remote.reflect_int 1 cont_F.measurable
  change (∫ x, F (-x) ∂noise) = (∫ x, F x ∂noise) at h
  have he (x : ℝ) : F (-x) = 1-F x := by rw [F_flip,F];ring
  simp_rw [he] at h
  rw [integral_sub (integrable_const _) F_integrable,integral_const,
    probReal_univ,one_smul] at h
  linarith

theorem F_before (hN : 0 < N) (hi : i ≤ N) :
    (∫ x in before N i, F x ∂noise) = (i/(N:ℝ))^2/2 := by
  rcases before_shape hN hi with ⟨rfl,he⟩|⟨rfl,he⟩|⟨z,he,hz⟩
  · simp [he]
  · rw [he,setIntegral_univ,F_avg,div_self (by positivity)];norm_num
  rw [he,F_left,hz]

theorem F_cell (hi : i < N) :
    (∫ x in cell N i, F x ∂noise) = ((i:ℝ)+1/2)/(N:ℝ)^2 := by
  have hn := Nat.zero_lt_of_lt hi
  have h := setIntegral_union (split_before N i).1 (cell_meas N i)
    F_integrable.integrableOn F_integrable.integrableOn
  rw [(split_before N i).2,F_before hn hi,F_before hn hi.le,Nat.cast_succ] at h
  rw [eq_sub_of_add_eq' h.symm]
  ring

end Wits.Gaussian.Resolution
