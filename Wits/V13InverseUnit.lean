/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseCurvature

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

def dist0 (j : ℤ) := max (0:ℝ) (max (j:ℝ) (-(j+1:ℝ)))
def away (p : Parameters) (q : ℝ) (j : ℤ) := max (dist0 j-cap p q) 0
def upper (p : Parameters) (q : ℝ) (j : ℤ) :=
  dens p 0 * Real.exp (-(away p q j)^2/(8*p.σ^2))
def weight5 (p : Parameters) (q : ℝ) (j : ℤ) :=
  p.k^2/64*upper p q j*(C2 p q)^2*(2+|(j:ℝ)|)^4

theorem endpoints (j : ℤ) (hv : v ∈ Icc (j:ℝ) ((j:ℝ)+1)) :
    dist0 j ≤ |v| ∧ |v| ≤ 1+|(j:ℝ)| := by
  refine ⟨max_le (abs_nonneg _) (max_le (hv.1.trans (le_abs_self _))
    ((neg_le_neg hv.2).trans (neg_le_abs v))),abs_le.mpr ?_⟩
  constructor <;> linarith only [hv.1,hv.2,neg_abs_le (j:ℝ),le_abs_self (j:ℝ)]

namespace Cell
variable (C : Cell p A B a b) {j : ℤ}
include C
theorem lower_x (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hj : Icc a b ⊆ Icc (j:ℝ) ((j:ℝ)+1)) (hx : x ∈ domain p A a b) :
    away p q j/2 ≤ |x| := by
  have hc : Continuous (coord p A) := continuous_iff_continuousAt.mpr fun v =>
    (analytic C.h v).continuousAt
  obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc C.ab.le hc.continuousOn hx
  rw [C.on_range hv,div_le_iff₀ (by norm_num : (0:ℝ)<2),away]
  exact max_le (by linarith only [(endpoints j (hj hv)).1,state_cap C.h hm v])
    (by positivity)

theorem unit_price (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hj : Icc a b ⊆ Icc (j:ℝ) ((j:ℝ)+1)) :
    (∫ x in domain p A a b, dens p x*loss p A B a b x) ≤ weight5 p q j*(b-a)^5 := by
  have hq := C2_nonnegative p ((Real.sqrt_nonneg _).trans hm)
  have hf (x) (hx : x ∈ domain p A a b) : dens p x ≤ upper p q j := by
    have he : dens p (away p q j/2) = upper p q j := by
      rw [upper,dens_formula,dens_formula]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero,mul_one]
      congr 2
      ring
    rw [←he]
    apply Stage.dens_down
    rw [abs_of_nonneg (div_nonneg (le_max_right _ _) (by norm_num))]
    exact C.lower_x hm hj hx
  have hg (v) (hv : v ∈ Icc a b) :
      |deriv (deriv (coord p A)) v| ≤ C2 p q*(2+|(j:ℝ)|)^2 :=
    (curvature C.h hm v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [(endpoints j (hj hv)).2]) 2) hq)
  have hc : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  have hn := mul_nonneg (Stage.dens_nn p 0) (Real.exp_pos (-(away p q j)^2/(8*p.σ^2))).le
  exact (C.inverse_cell hc hf hn (by positivity) hg).2.trans_eq (by unfold weight5 upper;ring)
end Cell
end Inverse

end Wits.Gaussian.V13
