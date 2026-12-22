/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignPrimitive

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

def span (ℓ : ℝ) := Icc (-ℓ/2) (ℓ/2)
structure Regular (ℓ : ℝ) (f g h : ℝ → ℝ) : Prop where
  pos : 0 < ℓ
  first : ∀ z ∈ span ℓ, HasDerivAt f (g z) z
  second : ∀ z ∈ span ℓ, HasDerivAt g (h z) z
  cc : ContinuousOn h (span ℓ)
namespace Regular
variable (S : Regular ℓ f g h)
include S
theorem order : -ℓ/2 ≤ ℓ/2 := by linarith [S.pos]
theorem fc : ContinuousOn f (span ℓ) := fun z hz => (S.first z hz).continuousAt.continuousWithinAt
theorem gc : ContinuousOn g (span ℓ) := fun z hz => (S.second z hz).continuousAt.continuousWithinAt
theorem parts :
    (∫ z in (-ℓ/2)..(ℓ/2), f z*poly ℓ z) = ∫ z in (-ℓ/2)..(ℓ/2), h z*I2 ℓ z := by
  have hu : uIcc (-ℓ/2) (ℓ/2) = span ℓ := uIcc_of_le S.order
  have h1 : IntervalIntegrable g volume (-ℓ/2) (ℓ/2) := by
    apply ContinuousOn.intervalIntegrable;rw [hu];exact S.gc
  have h2 : IntervalIntegrable h volume (-ℓ/2) (ℓ/2) := by
    apply ContinuousOn.intervalIntegrable;rw [hu];exact S.cc
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := g) (v := J ℓ) (v' := poly ℓ)
    (by rw [hu];exact S.first) (fun z _ => Design.second ℓ z) h1
    (by apply Continuous.intervalIntegrable;unfold poly;fun_prop)
  have he' := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := h) (v := I2 ℓ) (v' := J ℓ)
    (by rw [hu];exact S.second) (fun z _ => Design.first ℓ z) h2
    (by apply Continuous.intervalIntegrable;unfold J;fun_prop)
  obtain ⟨ha,hb,hc,hd⟩ := edges ℓ
  rw [he,he',ha,hb,hc,hd]
  ring

theorem signed_bound (hh : ∀ z ∈ span ℓ, q ≤ h z) :
    q*ℓ^5/360 ≤ ∫ z in (-ℓ/2)..(ℓ/2), f z*poly ℓ z := by
  rw [S.parts, mul_div_assoc,←mass,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on S.order
    (by apply Continuous.intervalIntegrable;unfold I2;fun_prop)
    (by apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le S.order]
        exact S.cc.mul (by unfold I2;fun_prop))
  intro z hz
  exact mul_le_mul_of_nonneg_right (hh z hz) (by unfold I2; positivity)
end Regular
end Design

end Wits.Gaussian.V13
