/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14BudgetLarge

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

theorem noise_eighteen : (∫ z : ℝ, z^18 ∂noise) = 34459425 := by
  have a := Transfer.noise_rec 16
  have b := Transfer.noise_rec 14
  have c := Transfer.noise_rec 12
  have d := Transfer.noise_rec 10
  have e := Transfer.noise_rec 8
  norm_num at a b c d e
  rw [a,b,c,d,e,Transfer.noise_eight]
  norm_num

theorem source_eighteen (p : Parameters) :
    (∫ x : ℝ, x^18 ∂p.source) = p.σ^18 * 34459425 := by
  rw [← TableBound.rescaled p,integral_map (by fun_prop)
    (by exact (measurable_id.pow_const 18).aestronglyMeasurable)]
  simp_rw [mul_pow]
  rw [integral_const_mul,noise_eighteen]

theorem max_power (x : ℝ) (n : ℕ) : (max 1 |x|)^n ≤ 1+|x|^n := by
  rcases le_total 1 |x| with h|h
  · rw [max_eq_right h];linarith
  rw [max_eq_left h,one_pow]
  exact le_add_of_nonneg_right (by positivity)

def polyTail (p : Parameters) (q : ℝ) :=
  p.k^2*(3+cap p q)^2+(6+3*cap p q+2+q)^2

theorem poly_tail (p : Parameters) (hq : 0 ≤ q) (x : ℝ) :
    |x|^16*Pzero p q x ≤ polyTail p q*(1+x^18) := by
  let s := max 1 |x|
  have hs : 1 ≤ s := le_max_left _ _
  have hx : |x| ≤ s := le_max_right _ _
  have hp := cap_pos p hq
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 3*|x|+cap p q)
    (show 3*|x|+cap p q ≤ (3+cap p q)*s by
      linarith only [hx,mul_le_mul_of_nonneg_left hs hp.le]) 2
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 6*|x|+3*cap p q+2+q)
    (show 6*|x|+3*cap p q+2+q ≤ (6+3*cap p q+2+q)*s by
      linarith only [hx,mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*cap p q+2+q by positivity)]) 2
  have h3 : Pzero p q x ≤ polyTail p q*s^2 :=
    (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg (p.k))) h2).trans_eq
      (by unfold polyTail;ring)
  have h4 := max_power x 18
  rw [show |x|^18 = x^18 by rw [← abs_pow,abs_of_nonneg (Even.pow_nonneg (by decide : Even 18) x)]] at h4
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx 16) h3
    (by unfold Pzero;positivity) (by positivity)).trans ?_
  rw [show s^16*(polyTail p q*s^2) = polyTail p q*s^18 by ring]
  exact mul_le_mul_of_nonneg_left h4 (by unfold polyTail;positivity)

end Wits.Gaussian.V14
