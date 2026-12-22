/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Transport

@[expose] public section
/- Exact second, fourth, and eighth noise moments in S17. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

theorem normal_int (n : ℕ) : Integrable (fun z : ℝ => z^n * gaussianPDFReal 0 1 z) := by
  have hi : Integrable (fun z : ℝ => z^n * Real.exp (-(1/2)*z^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (show (0:ℝ) < 1/2 by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n) : -1 < (n:ℝ))
  apply (hi.const_mul unitFactor).congr
  filter_upwards with z
  rw [normalize,W,zero_sub,neg_sq,show -(1/2:ℝ)*z^2 = -z^2/2 by ring]
  ring

theorem noise_int (n : ℕ) : Integrable (fun z : ℝ => z^n) noise := by
  have e := (shift_iff 0 (show Measurable (fun z : ℝ => z^n) by fun_prop)).mpr (normal_int n)
  simpa using e
theorem noise_rec (n : ℕ) :
    (∫ z : ℝ, z^(n+2) ∂noise) = (n+1:ℝ) * ∫ z : ℝ, z^n ∂noise := by
  let v := gaussianPDFReal 0 1
  have hv (z : ℝ) : HasDerivAt v (-z * v z) z := by
    have he : v = (fun x => unitFactor * W x 0) := funext (normalize 0)
    rw [he]
    convert (WD z 0).const_mul unitFactor using 1
    ring
  have hu (z : ℝ) : HasDerivAt (fun x => x^(n+1)) (((n:ℝ)+1)*z^n) z := by
    simpa using! (hasDerivAt_id' z).pow (n+1)
  have q (z : ℝ) : z^(n+1)*(-z * v z) = -(z^(n+2)*v z) := by ring
  have q' (z : ℝ) : ((n:ℝ)+1)*z^n*v z = ((n:ℝ)+1)*(z^n*v z) := by ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    (by simp only [Pi.mul_def,q];exact (normal_int (n+2)).neg)
    (by simp only [Pi.mul_def,q']; exact (normal_int n).const_mul _) (normal_int (n+1))
  simp_rw [q,q',integral_neg,integral_const_mul,neg_inj] at h
  unfold noise
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa only [smul_eq_mul,mul_comm] using h

theorem noise_four : (∫ z : ℝ, z^4 ∂noise) = 3 := by
  have e := noise_rec 2
  rw [show (∫ z : ℝ, z^2 ∂noise) = 1 from unit_second.2] at e
  norm_num at e
  exact e
theorem noise_eight : (∫ z : ℝ, z^8 ∂noise) = 105 := by
  have e := noise_rec 6
  have f := noise_rec 4
  norm_num at e f
  rw [e,f,noise_four]
  norm_num
theorem noise_center : Integrable (fun z : ℝ => (z^2-1)^2) noise ∧
    (∫ z : ℝ, (z^2-1)^2 ∂noise) = 2 := by
  simp_rw [show ∀ z : ℝ, (z^2-1)^2 = z^4-2*z^2+1 by intro z;ring]
  have hi : Integrable (fun z : ℝ => z^4-2*z^2) noise := (noise_int 4).sub ((noise_int 2).const_mul 2)
  refine ⟨hi.add (integrable_const _),?_⟩
  rw [integral_add hi (integrable_const _),integral_sub (noise_int _) ((noise_int _).const_mul _),
    integral_const_mul,noise_four,show (∫ z : ℝ, z^2 ∂noise) = 1 from unit_second.2]
  norm_num

theorem snd_moment (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun p : Ω × ℝ => p.2^n) (μ.prod noise) ∧
      (∫ p : Ω × ℝ, p.2^n ∂μ.prod noise) = μ.real univ * ∫ z : ℝ, z^n ∂noise := by
  have h : Integrable (fun p : Ω × ℝ => p.2^n) (μ.prod noise) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod (noise_int n)
  exact ⟨h,by rw [integral_prod _ h];simp only [integral_const,smul_eq_mul]⟩
end Wits.Gaussian.Transfer
