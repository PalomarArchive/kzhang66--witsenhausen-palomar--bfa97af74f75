/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Budget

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
def φ (v y : ℝ) := gaussianPDFReal v 1 y
def root (v y : ℝ) := Real.sqrt (φ v y)
def hell (u v y : ℝ) := (root u y - root v y)^2
def movement (u v y : ℝ) := (u-v)^2 * φ u y

theorem φ_pos (u y : ℝ) : 0 < φ u y := gaussianPDFReal_pos _ _ _ one_ne_zero
theorem root_sq (u y : ℝ) : root u y ^ 2 = φ u y := Real.sq_sqrt (φ_pos _ _).le

theorem affinity (u v y : ℝ) :
    root u y * root v y = Real.exp (-((u-v)^2)/8) * φ ((u+v)/2) y := by
  have hn := φ_pos ((u+v)/2) y
  apply (sq_eq_sq₀ (by unfold root; positivity) (by positivity)).mp
  rw [mul_pow,root_sq,root_sq,φ,φ,φ,normalize,normalize,normalize]
  simp only [W,sq]
  ring_nf
  simp only [sq,← Real.exp_add]
  ring_nf
  rw [mul_assoc,mul_assoc (unitFactor^2),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem hell_row (u v : ℝ) :
    Integrable (hell u v) ∧ (∫ y, hell u v y) ≤ (u-v)^2/4 := by
  have he : hell u v = fun y => φ u y + φ v y - (2*Real.exp (-((u-v)^2)/8)) * φ ((u+v)/2) y := by
    funext y
    rw [hell,sub_sq,root_sq,root_sq,mul_assoc,affinity]
    ring
  have hi (u : ℝ) : Integrable (φ u) := integrable_gaussianPDFReal _ _
  have hj (u : ℝ) : (∫ y, φ u y) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have ha : Integrable (fun y => φ u y + φ v y) := (hi u).add (hi v)
  rw [he]
  refine ⟨ha.sub ((hi _).const_mul _),?_⟩
  rw [integral_sub ha ((hi _).const_mul _),integral_add (hi _) (hi _),integral_const_mul,
    hj,hj,hj]
  linarith only [Real.add_one_le_exp (-((u-v)^2)/8)]

theorem hell_bill (hu : Measurable U) (hv : Measurable V)
    (hi : Integrable (fun x => (U x-V x)^2) μ) (hd : (∫ x, (U x-V x)^2 ∂μ) ≤ d^2) :
    Bill μ (fun x => hell (U x) (V x)) ((d/2)^2) := by
  refine bill_of_rows (fun _ _ => sq_nonneg _) ?_ (fun x => (hell_row _ _).1)
    (fun x => (hell_row _ _).2) (hi.div_const _) ?_
  · unfold Function.uncurry hell root φ gaussianPDFReal
    fun_prop
  rw [integral_div]
  linarith

theorem move_bill (hu : Measurable U) (hv : Measurable V)
    (hi : Integrable (fun x => (U x-V x)^2) μ) (hd : (∫ x, (U x-V x)^2 ∂μ) ≤ d^2) :
    Bill μ (fun x => movement (U x) (V x)) (d^2) := by
  refine bill_of_rows (fun x y => mul_nonneg (sq_nonneg _) (φ_pos (U x) y).le)
    ?_ (fun x => (integrable_gaussianPDFReal (U x) 1).const_mul _) ?_ hi hd
  · unfold Function.uncurry movement φ gaussianPDFReal
    fun_prop
  intro x
  simp [movement,φ,integral_const_mul,integral_gaussianPDFReal_eq_one _ one_ne_zero]
end Swap

end Wits.Gaussian.V11
