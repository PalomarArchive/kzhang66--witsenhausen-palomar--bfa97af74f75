/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14JumpCount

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

theorem diskMax_pos (p : Parameters) (q r : ℝ) : 0 < diskMax p q r := by
  have hn : 0 ≤ quartic q r := integral_nonneg fun _ => by positivity
  have hp := p.hk
  unfold diskMax
  positivity

theorem exp_comparison (p : Parameters) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    2*diskMax p q r ≤ (2*(1+512/p.k^2)) * Real.exp (r^2/2) * (1+q+r)^4 := by
  have hp := p.hk
  have h1 : 1 ≤ (1+q+r)^4 := one_le_pow₀ (by linarith)
  have h2 := Real.one_le_exp (by positivity : 0 ≤ r^2/2)
  have h3 := one_le_mul_of_one_le_of_one_le h2 h1
  have hu : quartic q r ≤ 32*(1+q+r)^4 := by linarith only [quartic_bound q r,h1]
  have hv := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 16/p.k^2 * Real.exp (r^2/2))
  unfold diskMax
  rw [show 512 / p.k^2 = (32:ℝ) * (16 / p.k^2) by ring]
  linarith only [h3,hv]

theorem disk_log_le (p : Parameters) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Real.log (2*diskMax p q r) ≤ 2*(1+512/p.k^2) + r^2/2 + 4*(1+q+r) := by
  have hp := p.hk
  have h1 : 0 < 2*(1+512/p.k^2) := by positivity
  have h2 : 0 < 1+q+r := by positivity
  have h3 := Real.log_le_log (mul_pos zero_lt_two (diskMax_pos p q r)) (exp_comparison p hq hr)
  rw [Real.log_mul (mul_pos h1 (Real.exp_pos _)).ne' (pow_pos h2 4).ne',Real.log_mul h1.ne' (by positivity),
    Real.log_exp,Real.log_pow] at h3
  norm_num at h3
  linarith only [h3,Real.log_le_sub_one_of_pos h1,Real.log_le_sub_one_of_pos h2]

def jumpScale (p : Parameters) (q : ℝ) :=
  5+q+3*rad p q+2*cap p q+2

def jumpConstant (p : Parameters) (q : ℝ) :=
  (2*(1+512/p.k^2) + (jumpScale p q)^2/2 + 4*jumpScale p q) / Real.log 2

theorem scale_ineq (p : Parameters) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    1+q+(rad p q+2*jumpRadius p q r) ≤ jumpScale p q * (1+r) := by
  have hc := cap_pos p hq
  have hp := p.hk
  have ha : 0 < rad p q := by unfold rad; positivity
  unfold jumpRadius jumpScale
  linarith only [mul_nonneg ha.le hr,mul_nonneg hc.le hr,mul_nonneg hq hr,hr]

end Wits.Gaussian.V14
