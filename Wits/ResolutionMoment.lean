/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionBins

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
theorem tail_two (c : ℝ) : (∫ z in Ici c, z^2-1 ∂noise) = c*bell c := by
  have h2 (x : ℝ) : HasDerivAt (fun t => -(t*bell t)) ((x^2-1)*bell x) x := by
    have he : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [he]
    convert ((hasDerivAt_id' x).mul ((WD x 0).const_mul unitFactor)).neg using 1
    ring
  have hf : Integrable (fun z => -(z*bell z)) := by
    have hsimpa := (normal_int 1).neg
    simp only [pow_one] at hsimpa
    exact hsimpa
  have hi : Integrable (fun z => (z^2-1)*bell z) := by
    simp_rw [sub_mul,one_mul]
    exact (normal_int 2).sub (by have hsimpa := normal_int 0; simp only [pow_zero,one_mul] at hsimpa; exact hsimpa)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c)
    (fun x _ => h2 x) hi.integrableOn hf.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (fun x _ => h2 x) hi.integrableOn ht
  rw [zero_sub,neg_neg] at he
  rw [← integral_indicator measurableSet_Ici,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← he,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ici c <;> simp [hz,bell,mul_comm]

def centered (c x : ℝ) := x^2-1-c*x
theorem centered_int (c : ℝ) : Integrable (centered c) noise :=
  ((noise_int 2).sub (integrable_const _)).sub (Remote.centered_noise.1.const_mul c)
theorem centered_total (c : ℝ) : (∫ x, centered c x ∂noise) = 0 := by
  unfold centered
  have hi : Integrable (fun z => z^2-1) noise := (noise_int 2).sub (integrable_const _)
  rw [integral_sub hi (Remote.centered_noise.1.const_mul _),
      integral_sub (noise_int 2) (integrable_const _),integral_const_mul,Remote.centered_noise.2,
      show (∫ x : ℝ, x^2 ∂noise) = 1 from unit_second.2]
  simp
theorem centered_left (z c : ℝ) : (∫ x in Iio z, centered c x ∂noise) = (c-z)*bell z := by
  have hh := integral_add_compl measurableSet_Ici (centered_int c) (s := Ici z)
  rw [centered_total,compl_Ici] at hh
  have hr : (∫ x in Ici z, centered c x ∂noise) = (z-c)*bell z := by
    have hi : Integrable (fun z => z^2-1) noise := (noise_int 2).sub (integrable_const _)
    unfold centered
    rw [integral_sub hi.integrableOn
      (Remote.centered_noise.1.const_mul _).integrableOn,integral_const_mul,
      moment_tail,tail_two,sub_mul]
  linarith only [hr,hh]

end Wits.Gaussian.Resolution
