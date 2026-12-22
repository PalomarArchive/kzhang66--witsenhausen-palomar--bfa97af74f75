/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {d b t x r z : ℝ}

theorem low_side (h : Design d b t) (hr : 0 ≤ r)
    (hy : b*r ≤ slope d*(r+max x 0)+z) :
    t*r^2 ≤ d*x^2+z^2 := by
  have hd := h.pos
  have hm := (constants h).2.1
  have hw : (b-slope d)*r ≤ slope d*(max x 0)+z := by linarith only [hy]
  have hq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hm.le) hr) hw 2
  have ht : (max x 0)^2 ≤ x^2 := by
    rcases le_total x 0 with h'|h'
    · rw [max_eq_right h']; nlinarith
    · rw [max_eq_left h']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < d+(slope d)^2)
  have hp := mul_le_mul_of_nonneg_left ht (show 0 ≤ d*(d+(slope d)^2) by positivity)
  have h1 := mul_le_mul_of_nonneg_right h.margin (sq_nonneg r)
  have h2 := mul_le_mul_of_nonneg_left hq hd.le
  linarith only [hp,h1,h2,sq_nonneg (d*max x 0-slope d*z)]

theorem high_side (h : Design d b t) (hr : 0 ≤ r) (hx : r ≤ x)
    (he : d*x^2+z^2 < t*r^2) :
    x ≤ (1+window d)*r ∧ b*r < target d*r+z := by
  have hd := h.pos
  constructor
  · by_contra! hg
    have hq := pow_le_pow_left₀ (by unfold window;positivity : 0 ≤ (1+window d)*r) hg.le 2
    linarith only [he,mul_le_mul_of_nonneg_left hq hd.le,mul_le_mul_of_nonneg_right h.late
      (sq_nonneg r),sq_nonneg z]
  by_contra! hg
  have hz : (target d-b)*r ≤ -z := by linarith
  have hq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h.low.le) hr) hz 2
  linarith only [he,hq,mul_le_mul_of_nonneg_right h.miss (sq_nonneg r),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hx 2) hd.le]

theorem local_gain {K R u : ℝ} (h : Design d b t) (hk : 0 < K) (hr : 0 ≤ r)
    (hx : r ≤ x) (hx' : x ≤ (1+window d)*r) (hR : 0 ≤ R)
    (hu : K*d^2*r^2 ≤ K*(u-r)^2+R) :
    K*((target d)*r-x)^2 + K*((d-window d)^2-(target d-1)^2)*r^2 ≤ K*(u-x)^2+R := by
  obtain ⟨_,_,ha,_,hw,hw',hg⟩ := constants h
  have h1 : (target d*r-x)^2 ≤ ((target d-1)*r)^2 :=
    pow_le_pow_left₀ (by linarith [mul_le_mul_of_nonneg_right hw' hr]) (by linarith) 2
  have h2 : K*((d-window d)*r)^2 ≤ K*(u-x)^2+R := by
    by_cases ha' : (d-window d)*r ≤ u-x
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by exact mul_nonneg (by linarith) hr) ha' 2) hk.le) (le_add_of_nonneg_right hR)
    have hp : (u-r)^2-(u-x)^2 ≤ (d*r)^2-((d-window d)*r)^2 := by
      have ht : 0 ≤ d := h.pos.le
      have hA := mul_le_mul_of_nonneg_left (not_le.mp ha').le (sub_nonneg.mpr hx)
      have hB := mul_le_mul_of_nonneg_left (show x-r ≤ window d*r by linarith)
        (show 0 ≤ (d-window d)*r by exact mul_nonneg (by linarith) hr)
      have hC := pow_le_pow_left₀ (sub_nonneg.mpr hx) (show x-r ≤ window d*r by linarith) 2
      linarith only [hA,hB,hC]
    linarith only [hu,mul_le_mul_of_nonneg_left hp hk.le]
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hk.le]

theorem gain_large {K : ℝ} (h : Design d b t) (hk : 0 < K) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ K*((d-window d)^2-(target d-1)^2)*r^2 := by
  obtain ⟨_,_,ha,_,_,_,hg⟩ := constants h
  have h1 := mul_pos hk (sub_pos.mpr (pow_lt_pow_left₀ hg (sub_nonneg.mpr ha.le) (by decide : (2:ℕ) ≠ 0)))
  filter_upwards [quadratic_wins h1 0 1] with r hr
  linarith only [hr]
end Wits.Gaussian.Remote
