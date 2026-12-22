/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSmall

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open scoped ComplexConjugate
variable {a b c u z : ℂ} {r M : ℝ} {f : ℂ → ℂ}

theorem center_bound (hf : Differentiable ℂ f) (hr : 0 < r)
    (h : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M) : ‖f c‖ ≤ M := by
  have h1 (z) (hz : z ∈ Metric.sphere c r) : ‖(z-c)⁻¹ • f z‖ ≤ M/r := by
    rw [norm_smul,norm_inv,← dist_eq_norm,Metric.mem_sphere.mp hz,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (h z hz) hr.le
  have hu := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le h1
  have hg : DiffContOnCl ℂ f (Metric.ball c r) :=
    ⟨hf.differentiableOn,hf.continuous.continuousOn⟩
  rw [hg.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self hr),
    mul_div_cancel₀ _ hr.ne'] at hu
  exact hu

def peel (f : ℂ → ℂ) (c a : ℂ) (r : ℝ) (z : ℂ) :=
  dslope f a z * ((r:ℂ)^2 - conj (a-c)*(z-c))

theorem peel_entire (hf : Differentiable ℂ f) (c a : ℂ) (r : ℝ) :
    Differentiable ℂ (peel f c a r) := by
  have hd : Differentiable ℂ (dslope f a) := by
    intro z
    by_cases he : z = a
    · subst z
      obtain ⟨p,hp⟩ := hf.analyticAt a
      exact hp.has_fpower_series_dslope_fslope.differentiableAt
    exact (differentiableAt_dslope_of_ne he).mpr (hf z)
  exact hd.mul (differentiable_const _ |>.sub
    ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _))))

theorem zero_dslope (ha : f a = 0) (z : ℂ) : (z-a)*dslope f a z = f z := by
  simpa only [smul_eq_mul,ha,sub_zero] using sub_smul_dslope f a z

theorem peel_sphere (ha : f a = 0) (hz : z ∈ Metric.sphere c r) :
    ‖peel f c a r z‖ = r * ‖f z‖ := by
  have hn : ‖z-c‖ = r := by rwa [Metric.mem_sphere,dist_eq_norm] at hz
  have he : (r:ℂ)^2 = conj (z-c)*(z-c) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_cast
  have h : (r:ℂ)^2 - conj (a-c)*(z-c) = conj (z-a)*(z-c) := by
    rw [he,← sub_mul,← map_sub,sub_sub_sub_cancel_right]
  rw [peel,h,norm_mul,norm_mul,Complex.norm_conj,hn,← zero_dslope ha z,norm_mul]
  ring

theorem peel_center (ha : f a = 0) (hr : 0 < r) (hh : dist a c ≤ r/2) :
    2*r * ‖f c‖ ≤ ‖peel f c a r c‖ := by
  have hn : ‖c-a‖ ≤ r/2 := by rw [← dist_eq_norm,dist_comm];exact hh
  rw [peel,sub_self,mul_zero,sub_zero,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,← zero_dslope ha c,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hr.le (norm_nonneg (dslope f a c)))]

end Wits.Gaussian.V14
