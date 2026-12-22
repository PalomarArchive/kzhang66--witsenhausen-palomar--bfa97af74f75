/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14JumpUniform
public import Wits.FifthRoot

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
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}

def bandWeight (p : Parameters) (q : ℝ) (j : ℤ) := (weight5 p q j)^(1/5:ℝ)
def gaussianSlope (p : Parameters) := 1/(320*p.σ^2)
def offset (p : Parameters) (q : ℝ) := (1 + cap p q)^2/(8*p.σ^2) + 128*p.σ^2
def weightBase (p : Parameters) (q : ℝ) :=
  (p.k^2/4*dens p 0*(C2 p q)^2*Real.exp (offset p q))^(1/5:ℝ)

theorem density_pos0 (p : Parameters) : 0 < dens p 0 :=
  gaussianPDFReal_pos _ _ _ p.Vpos

theorem band_eq (p : Parameters) (q : ℝ) (j : ℤ) :
    0 ≤ bandWeight p q j ∧ bandWeight p q j ^5 = weight5 p q j := by
  have hp := density_pos0 p
  have hi : 0 ≤ weight5 p q j := by unfold weight5 upper; positivity
  exact ⟨Real.rpow_nonneg hi _,Spline.fifth_root_of_profile hi⟩

theorem slope_pos (p : Parameters) : 0 < gaussianSlope p :=
  one_div_pos.mpr (mul_pos (by norm_num) (pow_pos p.hs 2))

theorem base_eq (p : Parameters) (q : ℝ) :
    0 ≤ weightBase p q ∧ (weightBase p q)^5 =
      p.k^2/4*dens p 0*(C2 p q)^2*Real.exp (offset p q) := by
  have hd := density_pos0 p
  unfold weightBase
  exact ⟨Real.rpow_nonneg (by positivity) _,Spline.fifth_root_of_profile (by positivity)⟩

theorem away_estimate (p : Parameters) (q : ℝ) (j : ℤ) :
    |(j:ℝ)| ≤ away p q j + (1+cap p q) := by
  have h1 : (j:ℝ) ≤ dist0 j :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : -((j:ℝ)+1) ≤ dist0 j :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 : dist0 j - cap p q ≤ away p q j := le_max_left _ _
  rw [abs_le]
  constructor <;> linarith

theorem exponent_bound (p : Parameters) (q : ℝ) (j : ℤ) :
    -(away p q j)^2/(8*p.σ^2) + 4*|(j:ℝ)| ≤
      offset p q + 5 * (-2 * gaussianSlope p * (j:ℝ)^2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (away_estimate p q j) 2
  have h2 := sq_nonneg (away p q j - (1+cap p q))
  have h3 := sq_nonneg (|(j:ℝ)|-64*p.σ^2)
  have hs := p.hs
  unfold offset gaussianSlope
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  rw [add_mul,add_mul,div_mul_eq_mul_div,
    show -(away p q j)^2*p.σ^2/(8*p.σ^2) = -(away p q j)^2/8 by field_simp;,
    show ((1+cap p q)^2/(8*p.σ^2) + 128*p.σ^2)*p.σ^2 =
      ((1+cap p q)^2/8 + 128*p.σ^4) by field_simp;,
    show 5 * (-2 * (1/(320*p.σ^2)) * (j:ℝ)^2)*p.σ^2 = -(j:ℝ)^2/32 by field_simp;ring]
  rw [sq_abs] at h1
  have he : |(j:ℝ)|^2 = (j:ℝ)^2 := sq_abs _
  nlinarith only [h1,h2,h3,he]

theorem poly_exp (x : ℝ) : (2+|x|)^4 ≤ 16*Real.exp (4*|x|) := by
  have h1 : 2+|x| ≤ 2*Real.exp |x| := by
    linarith only [Real.add_one_le_exp |x|,abs_nonneg x]
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [mul_pow,← Real.exp_nat_mul] at h2
  norm_num at h2
  exact h2

end Wits.Gaussian.V14
