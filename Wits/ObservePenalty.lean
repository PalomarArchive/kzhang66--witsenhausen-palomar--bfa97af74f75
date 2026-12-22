/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveOutside

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def reach (p : Parameters) := 8+4*(2+budget p)/p.k
def wt (p : Parameters) := 1+2*(reach p)^2
def fine (p : Parameters) := 8/p.k^2
theorem reach_min (p : Parameters) : 8 ≤ reach p := by
  have := p.hk;have := budget_pos p;unfold reach
  exact le_add_of_nonneg_right (by positivity)
theorem fine_pos (p : Parameters) : 0 < fine p := by have := p.Kpos;unfold fine;positivity
theorem wt_pos (p : Parameters) : 0 < wt p := by unfold wt;positivity

theorem large_cost {x u v : ℝ}
    (h0 : R h 0 ≤ (2+budget p)^2) (hv : Opt (p.k^2) (R h) x v)
    (hu : reach p * (1+|x|) < |u|) :
    size u ≤ fine p * (row (p.k^2) (R h) x u-row (p.k^2) (R h) x v) := by
  have he := reach_min p
  have hs : 8+8*|x| ≤ |u| := by
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 1+|x| by positivity)]
  have h1 : 8*|x| ≤ |u| := by linarith
  have h2 : 1 ≤ u^2 := by
    rw [←sq_abs];exact one_le_pow₀ (by linarith [abs_nonneg x])
  have h3 : 4*(2+budget p) ≤ p.k*|u| := by
    rw [mul_comm p.k,←div_le_iff₀ p.hk]
    have hi := le_mul_of_one_le_right (by linarith : 0 ≤ reach p)
      (le_add_of_nonneg_right (abs_nonneg x))
    apply le_trans _ (hi.trans hu.le)
    unfold reach;linarith
  have hk := p.Kpos
  have h4 := pow_le_pow_left₀ (by have := budget_pos p;positivity) h3 2
  rw [mul_pow p.k,sq_abs] at h4
  have he' : u^2/2 ≤ (u-x)^2-x^2 := by
    have h5 := mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
    have h6 := le_abs_self (u*x)
    rw [abs_mul] at h6
    linarith [sq_abs u,sq_nonneg u]
  unfold fine size
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  have h5 := hv 0
  unfold row at *
  linarith only [mul_le_mul_of_nonneg_left he' hk.le,h5,h0,h4,R_nn h u,
    mul_le_mul_of_nonneg_left h2 hk.le,mul_nonneg hk.le (sq_nonneg u)]

theorem away_row {x u v r a : ℝ}
    (h0 : R h 0 ≤ (2+budget p)^2) (hv : Opt (p.k^2) (R h) x v)
    (ha : reach p*(1+a) ≤ r) :
    away r u ≤ fine p * (row (p.k^2) (R h) x u-row (p.k^2) (R h) x v) +
      wt p*away a x := by
  have hf := mul_nonneg (fine_pos p).le (sub_nonneg.mpr (hv u))
  have hw := mul_nonneg (wt_pos p).le (away_nn a x)
  by_cases hu : reach p * (1+|x|) < |u|
  · exact (away_le _ _).trans ((large_cost h0 hv hu).trans (le_add_of_nonneg_right hw))
  by_cases hr : r < |u|
  · have hp : 0 < reach p := by linarith [reach_min p]
    have hx : a < |x| := by
      apply lt_of_add_lt_add_left (a := (1:ℝ))
      exact lt_of_mul_lt_mul_left (ha.trans_lt (hr.trans_le (le_of_not_gt hu))) hp.le
    apply le_add_of_nonneg_of_le hf
    rw [away,if_pos hr,away,if_pos hx]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hu) 2
    rw [sq_abs,mul_pow] at ht
    have hi : (1+|x|)^2 ≤ 2*(1+x^2) := by linarith [sq_nonneg (1-|x|),sq_abs x]
    unfold wt size
    linarith only [ht,mul_le_mul_of_nonneg_left hi (sq_nonneg (reach p)),sq_nonneg x]
  rw [away,if_neg hr]
  exact add_nonneg hf hw

end Wits.Gaussian.Observe
