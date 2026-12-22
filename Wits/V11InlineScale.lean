/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineGrowth
public import Wits.Qualitative

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
def rescale (r : ℝ) (T : ℝ → ℝ) (x : ℝ) := T (r*x)/r
def centeredNormal (s : ℝ) := gaussianReal 0 ⟨s^2,sq_nonneg s⟩
variable {r s : ℝ}

theorem restore_policy (hr : 0 < r) (T : ℝ → ℝ) : rescale r⁻¹ (rescale r T) = T := by
  funext x
  simp only [rescale,mul_inv_cancel_left₀ hr.ne',div_inv_eq_mul,div_mul_cancel₀ _ hr.ne']

theorem scaled_gain (hr : 0 < r) : gain a (rescale r T) ↔ gain a T := by
  have h (u : ℝ) (hu : 0 < u) (S : ℝ → ℝ) (hS : gain a S) : gain a (rescale u S) := by
    intro x y
    have he := hS (u*x) (u*y)
    rw [←mul_sub,abs_mul,abs_of_pos hu] at he
    apply le_of_mul_le_mul_left _ hu
    rw [← abs_of_pos hu,← abs_mul,abs_of_pos hu]
    unfold rescale
    rw [show u*(S (u*x)/u-x-(S (u*y)/u-y)) = S (u*x)-u*x-(S (u*y)-u*y) by field_simp]
    linarith
  exact ⟨fun hh => (restore_policy hr T) ▸ h _ (inv_pos.mpr hr) _ hh,h r hr T⟩

theorem normal_scale (r s : ℝ) :
    (centeredNormal s).map (fun x => x/r) = centeredNormal (s/r) := by
  rw [show (fun x : ℝ => x/r) = fun x => r⁻¹*x by ext x;ring]
  rw [centeredNormal,centeredNormal,gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  change r⁻¹^2*s^2=(s/r)^2
  rw [div_pow,div_eq_mul_inv,inv_pow,mul_comm]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Z : Ω → ℝ}

theorem normalize_laws (hr : 0 < r) (hx : Measurable X) (hz : Measurable Z)
    (hp : μ.map X = centeredNormal s) (hq : μ.map Z = centeredNormal r)
    (hi : IndepFun X Z μ) :
    μ.map (fun w => X w/r) = centeredNormal (s/r) ∧ μ.map (fun w => Z w/r) = noise ∧
    IndepFun (fun w => X w/r) (fun w => Z w/r) μ := by
  have hm : Measurable (fun x : ℝ => x/r) := by fun_prop
  refine ⟨?_,?_,hi.comp hm hm⟩
  · change μ.map ((fun x : ℝ => x/r) ∘ X) = _
    rw [← Measure.map_map hm hx,hp,normal_scale]
  change μ.map ((fun x : ℝ => x/r) ∘ Z) = _
  rw [← Measure.map_map hm hz,hq,normal_scale,div_self hr.ne']
  unfold centeredNormal noise
  congr 1
  apply NNReal.eq
  first | (norm_num; done) | (norm_num; rfl) | (change (1:ℝ)^2 = 1; norm_num)

def sampleLoss (K : ℝ) (T h : ℝ → ℝ) (x z : ℝ) :=
  K*(T x-x)^2+(T x-h (T x+z))^2

theorem scale_loss (hr : 0 < r) (K : ℝ) (T h : ℝ → ℝ) (x z : ℝ) :
    sampleLoss K T h x z =
    r^2 * sampleLoss K (rescale r T) (rescale r h) (x/r) (z/r) := by
  unfold sampleLoss rescale
  rw [mul_div_cancel₀ _ hr.ne',←add_div,mul_div_cancel₀ _ hr.ne']
  field_simp


theorem rescale_feasible (hr : 0 < r) (K : ℝ) (T h : ℝ → ℝ) (μ : Measure Ω) (X Z : Ω → ℝ) :
    let L := fun w => sampleLoss K (rescale r T) (rescale r h) (X w/r) (Z w/r)
    (Integrable (fun w => sampleLoss K T h (X w) (Z w)) μ ↔ Integrable L μ) ∧
    (∫ w, sampleLoss K T h (X w) (Z w) ∂μ) = r^2*(∫ w, L w ∂μ) := by
  dsimp only
  simp_rw [scale_loss hr K T h]
  exact ⟨integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) _,integral_const_mul _ _⟩
end Inline

end Wits.Gaussian.V11
