/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14DiskLog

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

theorem jumpScale_pos (p : Parameters) (hq : 0 ≤ q) : 0 < jumpScale p q := by
  have hp := p.hk
  have hc := cap_pos p hq
  unfold jumpScale rad
  positivity

theorem jumpConstant_pos (p : Parameters) (hq : 0 ≤ q) : 0 < jumpConstant p q := by
  have hp := p.hk
  have hc := jumpScale_pos p hq
  exact div_pos (by positivity) (Real.log_pos (by norm_num))

theorem log_to_quadratic (p : Parameters) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    logJump p q r ≤ jumpConstant p q * (1+r)^2 := by
  let L := rad p q + 2*jumpRadius p q r
  have ha : 0 < rad p q := by have hp := p.hk;unfold rad;positivity
  have hL : 0 ≤ L := add_nonneg ha.le (mul_nonneg zero_le_two (jump_radius p hq hr).le)
  have hu : 1+q+L ≤ jumpScale p q * (1+r) := scale_ineq p hq hr
  have ht : L ≤ jumpScale p q * (1+r) := by linarith only [hu,hq]
  have hs := pow_le_pow_left₀ hL ht 2
  rw [mul_pow] at hs
  have h1 : 1+r ≤ (1+r)^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (jumpScale_pos p hq).le
  have h3 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hr).trans h1)
    (show 0 ≤ 2*(1+512/p.k^2) by have hp := p.hk;positivity)
  rw [logJump,jumpConstant,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((disk_log_le p hq hL).trans ?_) (Real.log_pos
    (by norm_num : (1:ℝ)<2)).le
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add (by simpa only [mul_one] using h3) ?_) ?_
  · exact (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (hu.trans h2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring)

theorem jump_count (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hr : 0 ≤ r) :
    (discontinuities B r).Finite ∧ ((discontinuities B r).ncard:ℝ) ≤
      jumpConstant p q * (1+r)^2 := by
  obtain ⟨hf,hb⟩ := jumps_bounded h hm hr
  exact ⟨hf,hb.trans (log_to_quadratic p ((Real.sqrt_nonneg _).trans hm) hr)⟩

end Wits.Gaussian.V14
