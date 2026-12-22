/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Rows

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem state_first (ha : ∀ v, AnalyticAt ℝ Q v) (K t : ℝ) :
    deriv (inverseState K Q) t = 1+(2*K)⁻¹*deriv (deriv Q) t :=
  ((hasDerivAt_id' t).add ((ha t).deriv.differentiableAt.hasDerivAt.const_mul _)).deriv

theorem state_second (ha : ∀ v, AnalyticAt ℝ Q v) (K t : ℝ) :
    deriv (deriv (inverseState K Q)) t = (2*K)⁻¹*deriv (deriv (deriv Q)) t := by
  rw [show deriv (inverseState K Q) = fun u => 1+(2*K)⁻¹*deriv (deriv Q) u from
    funext (state_first ha K)]
  exact (((ha t).deriv.deriv.differentiableAt.hasDerivAt.const_mul _).const_add _).deriv

theorem inv_first (ha : ∀ v, AnalyticAt ℝ F v) (hi : ∀ y, F (T y) = y)
    (hx : AnalyticAt ℝ T x) : deriv F (T x) ≠ 0 ∧ deriv T x = (deriv F (T x))⁻¹ := by
  have h1 := (ha _).differentiableAt.hasDerivAt.comp x hx.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (F ∘ T) 1 x := by
    rw [show F ∘ T = id from funext hi]
    exact hasDerivAt_id _
  have h3 := h1.unique h2
  exact ⟨left_ne_zero_of_mul_eq_one h3,eq_inv_of_mul_eq_one_right h3⟩

theorem inv_second (ha : ∀ v, AnalyticAt ℝ F v) (hi : ∀ y, F (T y) = y)
    (hx : AnalyticAt ℝ T x) :
    deriv (deriv T) x = -(deriv (deriv F) (T x)*deriv T x)/(deriv F (T x))^2 := by
  have he : deriv T =ᶠ[𝓝 x] fun y => (deriv F (T y))⁻¹ :=
    hx.eventually_analyticAt.mono fun _ h => (inv_first ha hi h).2
  rw [he.deriv_eq]
  exact (((ha _).deriv.differentiableAt.hasDerivAt.comp x
    hx.differentiableAt.hasDerivAt).inv (inv_first ha hi hx).1).deriv

theorem regular_choice (hk : 0 < K) (ha : ∀ v, AnalyticAt ℝ Q v)
    (ht : ∀ y, Last K Q y (T y)) (hu : ∀ v, Opt K Q x v → v = T x)
    (hd : deriv (inverseState K Q) (T x) ≠ 0) : AnalyticAt ℝ T x := by
  have hc : Continuous Q := continuous_iff_continuousAt.mpr fun y => (ha y).continuousAt
  have hm := mono_choice hk fun y => (ht y).1
  have h1 := hm.tendsto_nhdsLT x
  rw [hu _ (least_trace hk hc (fun y => (ht y).1) x).1] at h1
  have h2 := right_continuous hk hc ht x
  have h3 := continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp h1,continuousWithinAt_Ioi_iff_Ici.mp h2⟩
  exact (analytic_inverse (analytic_state K ha _) hd h3
    (fun y => inverse_state hk ha (ht y).1) hm).1

end Wits.Gaussian.V11
