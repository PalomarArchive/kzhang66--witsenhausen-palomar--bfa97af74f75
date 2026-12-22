/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignParts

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

namespace Regular
variable (S : Regular ℓ f g h)
include S
theorem quadratic (hq : 0 ≤ q) (hh : ∀ z ∈ span ℓ, q ≤ h z) :
    q^2*ℓ^5/720 ≤ ∫ z in (-ℓ/2)..(ℓ/2), (f z)^2 := by
  have hu : uIcc (-ℓ/2) (ℓ/2) = span ℓ := uIcc_of_le S.order
  have hc : Continuous (poly ℓ) := by unfold poly;fun_prop
  have h1 : IntervalIntegrable (fun z => q*(f z*poly ℓ z)) volume (-ℓ/2) (ℓ/2) := by
    apply ContinuousOn.intervalIntegrable; rw [hu]
    exact continuousOn_const.mul (S.fc.mul hc.continuousOn)
  have h2 : IntervalIntegrable (fun z => q^2/4*(poly ℓ z)^2) volume (-ℓ/2) (ℓ/2) := by
    apply Continuous.intervalIntegrable;fun_prop
  have h3 : IntervalIntegrable (fun z => (f z)^2) volume (-ℓ/2) (ℓ/2) := by
    apply ContinuousOn.intervalIntegrable; rw [hu];exact S.fc.pow _
  have he := intervalIntegral.integral_mono_on S.order (h1.sub h2) h3
    (fun z _ => by linarith only [sq_nonneg (f z - q/2*poly ℓ z)])
  rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,Design.norm] at he
  linarith only [he,mul_le_mul_of_nonneg_left (S.signed_bound hh) hq]

theorem active_free (hq : 0 ≤ q)
    (hh : (∀ z ∈ span ℓ, q ≤ h z) ∨ (∀ z ∈ span ℓ, h z ≤ -q)) (u v : ℝ) :
    q^2*ℓ^5/720 ≤ ∫ z in (-ℓ/2)..(ℓ/2), (f z-(u+v*z))^2 := by
  let e := fun z => f z-(u+v*z)
  have se : Regular ℓ e (fun z => g z-v) h := by
    refine ⟨S.pos,?_,?_,S.cc⟩
    · intro z hz
      simpa only [mul_one] using
        (S.first z hz).fun_sub (((hasDerivAt_id' z).const_mul v).const_add u)
    exact fun z hz => (S.second z hz).sub_const v
  rcases hh with he|he
  · exact se.quadratic hq he
  have sn : Regular ℓ (fun z => -e z) (fun z => -(g z-v)) (fun z => -h z) :=
    ⟨S.pos,fun z hz => (se.first z hz).fun_neg,fun z hz => (se.second z hz).fun_neg,S.cc.neg⟩
  simpa only [neg_sq,e] using sn.quadratic hq (fun z hz => by linarith [he z hz])
end Regular
end Design

end Wits.Gaussian.V13
