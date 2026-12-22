/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Affinity
public import Wits.V11SwapGrowth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
def logRatio (u v y : ℝ) := ((y-v)^2 - (y-u)^2)/2
def relative (u v y : ℝ) := 2*(φ v y-φ u y) + (2*logRatio u v y) * φ u y

theorem tangent (u v y t : ℝ) :
    (2*t)*φ u y ≤ relative u v y + 2*(Real.exp t-1)*φ v y := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-logRatio u v y)) (φ_pos u y).le
  have h2 : Real.exp (t-logRatio u v y) * φ u y = Real.exp t * φ v y := by
    rw [φ,φ,normalize,normalize,W,W,mul_left_comm,← Real.exp_add,
      mul_left_comm (Real.exp t),← Real.exp_add]
    unfold logRatio
    congr 2
    ring
  unfold relative
  linarith only [h1,h2]

theorem relative_nn (u v y : ℝ) : 0 ≤ relative u v y := by
  simpa using tangent u v y 0

theorem log_change (u v : ℝ) :
    Integrable (fun y => (2*logRatio u v y) * φ u y) ∧
    (∫ y, (2*logRatio u v y) * φ u y) = (u-v)^2 := by
  let g := fun y => 2*logRatio u v y
  have hm : Measurable g := by unfold g logRatio; fun_prop
  have he : (fun z => g (u+z)) = (fun z => (u-v)^2 + (2*(u-v))*z) := by
    funext z
    unfold g logRatio
    ring
  have hi : Integrable (fun z => g (u+z)) noise := by
    rw [he]
    exact (integrable_const _).add (Remote.centered_noise.1.const_mul _)
  refine ⟨(shift_iff u hm).mp hi,?_⟩
  change (∫ y, g y * gaussianPDFReal u 1 y) = _
  rw [← shift u hm,he,integral_add (integrable_const _) (Remote.centered_noise.1.const_mul _),
    integral_const_mul,Remote.centered_noise.2]
  simp

theorem relative_row (u v : ℝ) :
    Integrable (relative u v) ∧ (∫ y, relative u v y) = (u-v)^2 := by
  have hi (u : ℝ) : Integrable (φ u) := integrable_gaussianPDFReal _ _
  have hj (u : ℝ) : (∫ y, φ u y) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h0 : Integrable (fun y => φ v y-φ u y) := (hi _).sub (hi _)
  have hu := h0.const_mul 2
  obtain ⟨hl,he⟩ := log_change u v
  refine ⟨hu.add hl,?_⟩
  unfold relative
  rw [integral_add hu hl,integral_const_mul,integral_sub (hi _) (hi _),hj,hj,he]
  ring

theorem relative_bill (hu : Measurable U) (hv : Measurable V)
    (hi : Integrable (fun x => (U x-V x)^2) μ) (hd : (∫ x, (U x-V x)^2 ∂μ) ≤ d^2) :
    Bill μ (fun x => relative (U x) (V x)) (d^2) := by
  refine bill_of_rows (fun _ _ => relative_nn _ _ _) ?_
    (fun x => (relative_row _ _).1) (fun x => (relative_row _ _).2.le) hi hd
  unfold Function.uncurry relative logRatio φ gaussianPDFReal
  fun_prop
end Swap

end Wits.Gaussian.V11
