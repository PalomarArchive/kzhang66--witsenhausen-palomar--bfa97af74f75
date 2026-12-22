/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseState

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

def secant (a b x y v : ℝ) := x+(v-a)*(y-x)/(b-a)
theorem cross (hab : a < b) (hxy : x < y) :
    secant x y a b u ≤ v ↔ u ≤ secant a b x y v := by
  unfold secant
  rw [← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr hxy),
      ← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hab)]

theorem secant_mem (hab : a < b) (hxy : x < y) (hv : v ∈ Icc a b) :
    secant a b x y v ∈ Icc x y := by
  have hu := sub_pos.mpr hab
  have ht := sub_pos.mpr hxy
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hv.1) ht.le) hu.le)
  rw [secant,←le_sub_iff_add_le',div_le_iff₀ hu,mul_comm _ (b-a)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hv.2 a) ht.le

theorem secant_inverse (hab : a < b) (hxy : x < y) (v : ℝ) :
    secant x y a b (secant a b x y v) = v := by
  have hl := sub_pos.mpr hab
  have hr := sub_pos.mpr hxy
  unfold secant
  field_simp
  ring

theorem strict_secant (hab : a < b) (hxy : x < y) : StrictMono (secant a b x y) := by
  intro v w h
  unfold secant
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_right h a) (sub_pos.mpr hxy)) (sub_pos.mpr hab)) _
end Inverse

end Wits.Gaussian.V13
