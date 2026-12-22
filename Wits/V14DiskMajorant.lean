/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14EntireSecond

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}

def quartic (q r : ℝ) := ∫ t, (1+q+r+|t|)^4 ∂noise
def diskMax (p : Parameters) (q r : ℝ) :=
  1+16/p.k^2 * Real.exp (r^2/2) * quartic q r

theorem noise_poly (a : ℝ) (n i : ℕ) :
    Integrable (fun y => |y|^i * (a+|y|)^n) noise := by
  induction n generalizing i with
  | zero => simpa only [pow_zero,mul_one,abs_pow] using (Transfer.noise_int i).abs
  | succ n ih =>
    apply (((ih i).const_mul a).add (ih (i+1))).congr
    filter_upwards with y
    simp only [pow_succ,Pi.add_apply]
    ring

theorem quartic_int (q r : ℝ) : Integrable (fun y => (1+q+r+|y|)^4) noise := by
  simpa using noise_poly (1+q+r) 4 0

theorem quartic_bound (q r : ℝ) : quartic q r ≤ 8*((1+q+r)^4+3) := by
  let a := 1+q+r
  have hf (t : ℝ) : (a+|t|)^4 ≤ 8*(a^4+t^4) := by
    have h1 : (a+|t|)^2 ≤ 2*(a^2+|t|^2) := by nlinarith [sq_nonneg (a-|t|)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith only [h2,sq_nonneg (a^2-t^2)]
  have h : quartic q r ≤ ∫ t, 8*(a^4+t^4) ∂noise := by
    refine integral_mono (quartic_int q r)
      (((integrable_const _).add (Transfer.noise_int 4)).const_mul 8) hf
  rwa [integral_const_mul,integral_add (integrable_const _) (Transfer.noise_int 4),
    integral_const,probReal_univ,one_smul,Transfer.noise_four] at h

theorem jet2_mass (hc : Continuous g) (z : ℂ) :
    unitFactor * (∫ y, ‖jet2 g z y‖) =
    ∫ t, ‖secondFactor ((↑(z.re+t):ℂ)-z) (z-(g (z.re+t):ℂ))‖ *
      Real.exp (z.im^2/2) ∂noise := by
  let f := fun y : ℝ => ‖secondFactor ((y:ℂ)-z) (z-(g y:ℂ))‖ * Real.exp (z.im^2/2)
  have hm : Measurable f := by unfold f secondFactor;fun_prop
  rw [Transfer.shift (g := f) z.re hm,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [f,jet2]
  rw [norm_mul,complexW_norm,normalize,show W y z.re = W z.re y by unfold W;rw [sub_sq_comm]]
  ring

theorem jet2_bound (hc : Continuous g) (hq : 0 ≤ q)
    (hg : ∀ y, |g y| ≤ 2*|y|+q) (hz : ‖z‖ ≤ r) :
    ‖(unitFactor:ℂ) * (∫ y, jet2 g z y)‖ ≤ (32*Real.exp (r^2/2)) * quartic q r := by
  rw [norm_mul,Complex.norm_of_nonneg Wits.Gaussian.norm_pos.le]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    Wits.Gaussian.norm_pos.le) ?_
  rw [jet2_mass hc,quartic,←integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (norm_nonneg _)
    (Real.exp_pos _).le) ((quartic_int q r).const_mul _)
  filter_upwards with t
  have he : Real.exp (z.im^2/2) ≤ Real.exp (r^2/2) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) 2
    rw [sq_abs] at hh
    exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul (factor_point hq hg hz t) he (Real.exp_pos _).le (by positivity)).trans
    (le_of_eq (by ring))

end Wits.Gaussian.V14
