/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteWidth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
theorem tax (ha : 0 < a) (ha2 : 16 ≤ a^2) : 64*Wide.K a ≤ tau a := by
  have hl := log_floor ha2
  have h1 := Real.add_one_le_exp (a^2/2)
  have he : 2*a^2 ≤ exp (a^2) := by
    rw [show exp (a^2) = exp (a^2/2)^2 by rw [sq (exp (a^2/2)),← Real.exp_add];congr 1;ring]
    nlinarith [sq_nonneg (a^2-8)]
  have hx : 4*a^2*a^2 ≤ exp (2*a^2) := by
    rw [two_mul,Real.exp_add]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*a^2) he 2]
  unfold Wide.K tau
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hp : 0 < log (a^2) := by linarith
  have hh : 64 ≤ log (a^2)*4*a^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg a)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hx hp.le])

theorem loss_budget (ht : 0 ≤ t) (ht1 : t ≤ 3/16) (hk : 0 ≤ k) (hu : 64*k ≤ t) :
    (1-4*t)*(1+16*k) ≤ (1-5/4*t)^3 := by
  have h : 1-3*(5/4*t) ≤ (1-5/4*t)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (5/4*t)) (show 0 ≤ 3-5/4*t by linarith)]
  nlinarith [mul_nonneg hk ht]
end Wits.Gaussian.V13.Fin
