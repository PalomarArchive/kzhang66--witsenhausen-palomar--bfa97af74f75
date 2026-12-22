/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Dcoeff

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
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

def widthCeiling (p : Parameters) (q : ℝ) := 2*(3+cap p q)^2+160*p.σ^2

theorem decay_scale (p : Parameters) (q : ℝ) (j : ℤ) :
    (2+|(j:ℝ)|)^2 ≤ widthCeiling p q * Real.exp ((away p q j)^2/(80*p.σ^2)) := by
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 2+|(j:ℝ)|)
    (add_le_add_right (away_estimate p q j) (2:ℝ)) 2
  have hs := p.hs
  have h0 := Real.add_one_le_exp ((away p q j)^2/(80*p.σ^2))
  have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 160*p.σ^2 by positivity)
  have h2 : 1 ≤ Real.exp ((away p q j)^2/(80*p.σ^2)) :=
    Real.one_le_exp (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (3+cap p q))
  rw [mul_add,show 160*p.σ^2*((away p q j)^2/(80*p.σ^2)) = 2*(away p q j)^2 by
    field_simp;ring] at h1
  unfold widthCeiling
  linarith only [ha,h1,h3,sq_nonneg (away p q j-(3+cap p q)),sq_nonneg p.σ]

theorem decay_power (p : Parameters) (q : ℝ) (j : ℤ) :
    (2+|(j:ℝ)|)^14 * Real.exp (-(away p q j)^2/(8*p.σ^2)) ≤ widthCeiling p q ^ 10 := by
  have h1 : 1 ≤ 2+|(j:ℝ)| := by linarith [abs_nonneg (j:ℝ)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) (decay_scale p q j) 10
  rw [← pow_mul,mul_pow,← Real.exp_nat_mul] at h2
  have h3 := (pow_le_pow_right₀ h1 (by decide : 14 ≤ 2*10)).trans h2
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  push_cast
  rw [show 10*((away p q j)^2/(80*p.σ^2)) + -(away p q j)^2/(8*p.σ^2) = 0 by
    have hs := p.hs;field_simp;ring,Real.exp_zero,mul_one]

end Wits.Gaussian.V14
