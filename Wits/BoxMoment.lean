/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxTail

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
theorem moment_tail (c : ℝ) : (∫ z in Set.Ici c, z ∂noise) = bell c := by
  have h1 : Tendsto bell atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
    have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul unitFactor
    rw [mul_zero] at ht
    exact ht.congr (fun x => (bell_eq x).symm)
  have h2 (x : ℝ) : HasDerivAt (fun t => -bell t) (x*bell x) x := by
    have he : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [he]
    convert ((WD x 0).const_mul unitFactor).neg using 1
    ring
  have hi : Integrable (fun z => z*bell z) := by
    have hsimpa := Transfer.normal_int 1
    simp only [pow_one] at hsimpa
    exact hsimpa
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (fun x _ => h2 x) hi.integrableOn h1.neg
  rw [neg_zero,zero_sub,neg_neg] at he
  rw [← integral_indicator measurableSet_Ici,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← he,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Set.Ici c <;> simp [hz,bell,mul_comm]

theorem linear_tail (A B c : ℝ) :
    (∫ z in Set.Ici c, A-B*z ∂noise) = A*Q c-B*bell c := by
  rw [integral_sub (integrable_const _) ((Remote.centered_noise.1.const_mul B).integrableOn),
    integral_const_mul,moment_tail,setIntegral_const,smul_eq_mul,Q,mul_comm A]

theorem unit_quadratic (K v s r : ℝ) :
    Integrable (fun z : ℝ => K*(v-s*z)^2+r) noise ∧
    (∫ z : ℝ, K*(v-s*z)^2+r ∂noise) = K*(v^2+s^2)+r := by
  have he : (fun z : ℝ => K*(v-s*z)^2+r) =
      (fun z => (K*v^2+r-2*K*v*s*z)+K*s^2*z^2) := by ext z;ring
  have hi : Integrable (fun z => K*v^2+r-2*K*v*s*z) noise :=
    (integrable_const _).sub (Remote.centered_noise.1.const_mul _)
  have hz : Integrable (fun z : ℝ => z^2) noise := unit_second.1
  rw [he]
  refine ⟨hi.add (hz.const_mul _),?_⟩
  rw [integral_add hi (hz.const_mul _),integral_sub (integrable_const _)
    (Remote.centered_noise.1.const_mul _),integral_const,integral_const_mul,integral_const_mul,
    Remote.centered_noise.2,show (∫ z : ℝ, z^2 ∂noise) = 1 from unit_second.2,probReal_univ,one_smul]
  ring

end Wits.Gaussian.TableBound
