/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseTail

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

def cutoff (m : ℕ) := (m:ℝ)^((1:ℝ)/4)
def tailset (m : ℕ) := {x | cutoff m < |x|}
theorem cutoff_pow (m : ℕ) : (cutoff m)^4 = (m:ℝ) := by
  rw [cutoff,←Real.rpow_mul_natCast (by positivity)]
  norm_num
theorem tailset_meas (m : ℕ) : MeasurableSet (tailset m) :=
  measurableSet_lt measurable_const (continuous_id.abs.measurable)
theorem point (p : Parameters) (q : ℝ) (m : ℕ) (hx : x ∈ tailset m) :
    (m:ℝ)^4*Pzero p q x ≤ |x|^16*Pzero p q x := by
  have hl : (m:ℝ) ≤ |x|^4 := by
    rw [← cutoff_pow m]
    exact pow_le_pow_left₀ (by unfold cutoff; positivity) (le_of_lt hx) 4
  rw [show (16:ℕ) = 4*4 by decide, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4)
    (by unfold Pzero;positivity)
theorem old_budget (p : Parameters) (q : ℝ) (m : ℕ) :
    (m:ℝ)^4*(∫ x in tailset m, Pzero p q x ∂p.source) ≤
    ∫ x in tailset m, |x|^16*Pzero p q x ∂p.source := by
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x => by unfold Pzero;positivity)
    (tail_moment p q).integrableOn ?_
  filter_upwards [ae_restrict_mem (tailset_meas m)] with x hx
  exact point p q m hx

theorem vanishes (p : Parameters) (q : ℝ) :
    Tendsto (fun m : ℕ => ∫ x in tailset m, |x|^16*Pzero p q x ∂p.source) atTop (𝓝 0) := by
  let f := fun x => |x|^16*Pzero p q x
  have hf := tail_moment p q
  have h : Tendsto cutoff atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp tendsto_natCast_atTop_atTop
  have hl (x : ℝ) :
      Tendsto (fun m => (tailset m).indicator f x) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    filter_upwards [h.eventually (eventually_ge_atTop |x|)] with m hm
    exact (indicator_of_notMem (show x ∉ tailset m from not_lt.mpr hm) f).symm
  have he := tendsto_integral_of_dominated_convergence
    (F := fun m => (tailset m).indicator f) (f := fun _ => (0:ℝ)) _
    (fun m => (hf.indicator (tailset_meas m)).aestronglyMeasurable) hf.norm
    (fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) (.of_forall hl)
  rw [integral_zero] at he
  simpa only [integral_indicator (tailset_meas _),f] using he
end Inverse

end Wits.Gaussian.V13
