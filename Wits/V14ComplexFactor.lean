/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14DiskZeros
public import Wits.V13InverseUnit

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

def secondFactor (u v : ℂ) := 2 + 4*u*v + (u^2-1)*v^2
def thirdFactor (u v : ℂ) := 6*u + 6*(u^2-1)*v + (u^3-3*u)*v^2

theorem factor_bounds (hL : 1 ≤ L) (hu : ‖u‖ ≤ L) (hv : ‖v‖ ≤ 3*L) :
    ‖secondFactor u v‖ ≤ 32 * L^4 ∧ ‖thirdFactor u v‖ ≤ 78 * L^5 := by
  have hp : 0 ≤ L := zero_le_one.trans hL
  have h1 : ‖u^2-1‖ ≤ 2*L^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_one]
    linarith only [one_le_pow₀ hL (n := 2),pow_le_pow_left₀ (norm_nonneg _) hu 2]
  have h2 : ‖u^3-3*u‖ ≤ 4*L^3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_mul,Complex.norm_ofNat]
    linarith only [show L ≤ L^3 by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 3),
      hu,pow_le_pow_left₀ (norm_nonneg _) hu 3]
  have h3 : ‖v‖^2 ≤ (3*L)^2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  constructor
  · unfold secondFactor
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul,Complex.norm_ofNat,norm_pow]
    have hg : 2 + 4*‖u‖*‖v‖ + ‖u^2-1‖*‖v‖^2 ≤
        2 + 4*L*(3*L) + 2*L^2*(3*L)^2 := by gcongr
    exact hg.trans (by linarith only [one_le_pow₀ hL (n := 4),
      pow_le_pow_right₀ hL (by decide : 2 ≤ 4)])
  · unfold thirdFactor
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul,Complex.norm_ofNat,norm_pow]
    have hg : 6*‖u‖ + 6*‖u^2-1‖*‖v‖ + ‖u^3-3*u‖*‖v‖^2 ≤
        6*L + 6*(2*L^2)*(3*L) + 4*L^3*(3*L)^2 := by gcongr
    have h5 : L ≤ L^5 := by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 5)
    exact hg.trans (by linarith only [h5,pow_le_pow_right₀ hL (by decide : 3 ≤ 5)])

theorem factor_point (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q) (hz : ‖z‖ ≤ r) (t : ℝ) :
    ‖secondFactor ((↑(z.re+t):ℂ)-z) (z-(g (z.re+t):ℂ))‖ ≤ 32*(1+q+r+|t|)^4 := by
  have h1 := (Complex.abs_re_le_norm z).trans hz
  have h2 := (Complex.abs_im_le_norm z).trans hz
  have h3 := (norm_nonneg _).trans hz
  apply (factor_bounds (L := 1+q+r+|t|) (by linarith [abs_nonneg t]) ?_ ?_).1
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      add_sub_cancel_left,zero_sub,abs_neg]
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [hg (z.re+t),abs_add_le z.re t,abs_nonneg t]

end Wits.Gaussian.V14
