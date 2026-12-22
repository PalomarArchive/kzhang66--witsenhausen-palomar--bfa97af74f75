/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Sublevel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
namespace Response
variable (h : Response p A B)
include h
theorem flux_minimal (ht : Signal p T) (hu : Signal p U) (hm : Monotone U)
    (he : p.source.map T = p.source.map U) :
    (∫ v, ∫ x, flux p B U (x,v) ∂p.source) ≤ (∫ v, ∫ x, flux p B T (x,v) ∂p.source) := by
  have it := h.flux_int ht
  have iu := h.flux_int hu
  apply integral_mono_ae iu.integral_prod_right it.integral_prod_right
  filter_upwards [(integrable_prod_iff' it.aestronglyMeasurable).mp it |>.1,
    (integrable_prod_iff' iu.aestronglyMeasurable).mp iu |>.1] with v hv hv'
  obtain ⟨c,hc⟩ := compare_sign p v hm ht.1 he
  obtain ⟨ht1,ht2⟩ := level_id ht.1 p v
  obtain ⟨hu1,hu2⟩ := level_id hu.1 p v
  let D := fun x => testLevel T v x-testLevel U v x
  have hi : Integrable D p.source := ht1.sub hu1
  have hz : (∫ x, D x ∂p.source) = 0 := by
    unfold D
    rw [integral_sub ht1 hu1,ht2,hu2,mass,mass,he,sub_self]
  have h1 := (hi.const_mul (c-state p B v))
  have hle : (∫ x, flux p B U (x,v)+(c-state p B v)*D x ∂p.source) ≤
      ∫ x, flux p B T (x,v) ∂p.source := by
    apply integral_mono_ae (hv'.add h1) hv
    filter_upwards [hc] with x hx
    simp only [Pi.add_apply,flux,diffInd,D,testLevel] at *
    linarith only [hx]
  rwa [integral_add hv' h1,integral_const_mul,hz,mul_zero,add_zero] at hle

theorem sorted_cost (ht : Signal p T) (hu : Signal p U) (hm : Monotone U)
    (he : p.source.map T = p.source.map U) :
    p.cost U (p.fit A) ≤ p.cost T (p.fit A) := by
  have heq (S : ℝ → ℝ) (hs : Signal p S) :
      (∫ x, defect p A (S x) ∂p.source) = ∫ u, defect p A u ∂p.source.map S :=
    (integral_map hs.1.aemeasurable h.defect_cont.aestronglyMeasurable).symm
  have hh := h.integrated ht
  have hh' := h.integrated hu
  rw [heq T ht,he] at hh
  rw [heq U hu] at hh'
  unfold loss at hh hh'
  linarith only [hh,hh',mul_le_mul_of_nonneg_left (h.flux_minimal ht hu hm he)
    (show 0 ≤ 2*p.k^2 by positivity)]
end Response

theorem sorting (ha : Signal p A) (ht : Signal p T) (hu : Signal p U) (hm : Monotone U)
    (he : p.source.map T = p.source.map U) :
    p.cost U (p.fit A) ≤ p.cost T (p.fit A) ∧
    p.cost T (p.fit A)-p.cost U (p.fit A) = p.cost T (p.fit T)-p.cost U (p.fit U) := by
  obtain ⟨_,h⟩ := response_exists ha
  refine ⟨h.sorted_cost ht hu hm he,?_⟩
  have hg : gain p A T = gain p A U := by simp only [gain,fit,he]
  linarith only [hg,refit_saving ha ht,refit_saving ha hu]

theorem equal_risk (ht : Admissible p.source T Q) (hu : Admissible p.source U Q)
    (he : p.source.map T = p.source.map U) :
    (∫ w, squareErr T Q w ∂p.source.prod noise) =
      ∫ w, squareErr U Q w ∂p.source.prod noise := by
  rw [(law_risk ht).2,(law_risk hu).2,he]

theorem minimum_effort (ht : Signal p T) (hu : Signal p U) (hm : Monotone U)
    (he : p.source.map T = p.source.map U) :
    (∫ x, (U x-x)^2 ∂p.source) ≤ ∫ x, (T x-x)^2 ∂p.source := by
  have h := (sorting ht ht hu hm he).1
  unfold cost J at h
  rw [equal_risk (fit_ok ht) (fitted_cross hu ht) he] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_right h) p.Kpos
end Refit

end Wits.Gaussian.V13
