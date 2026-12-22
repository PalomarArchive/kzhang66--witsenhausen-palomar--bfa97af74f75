/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Rearrange

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit

theorem effort_identity (ht : Signal p T) :
    (∫ x, (T x-x)^2 ∂p.source) =
    (∫ v, v^2 ∂p.source.map T)+p.σ^2-2*(∫ x, x*T x ∂p.source) := by
  have hu : MemLp T 2 p.source :=
    (memLp_two_iff_integrable_sq ht.1.aestronglyMeasurable).mpr ht.2
  have hx : MemLp (fun x : ℝ => x) 2 p.source :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr p.source_moment.1
  have hj : Integrable (fun x => x*T x) p.source := hx.integrable_mul hu
  rw [integral_map ht.1.aemeasurable (show Measurable (fun v : ℝ => v^2) by fun_prop).aestronglyMeasurable,
    ← p.source_moment.2, ← integral_const_mul, ← integral_add ht.2 p.source_moment.1,
    ← integral_sub (show Integrable (fun x => T x^2+x^2) p.source from ht.2.add p.source_moment.1) (hj.const_mul 2)]
  exact integral_congr_ae (.of_forall fun x => by simp only [Pi.add_apply]; ring)

theorem cross_iff (ht : Signal p T) (hu : Signal p U)
    (he : p.source.map T = p.source.map U) :
    (∫ x, (U x-x)^2 ∂p.source) ≤ (∫ x, (T x-x)^2 ∂p.source) ↔
    (∫ x, x*T x ∂p.source) ≤ (∫ x, x*U x ∂p.source) := by
  rw [effort_identity ht,effort_identity hu,he]
  constructor <;> intro hh <;> linarith

theorem max_cross (ht : Signal p T) (hu : Signal p U) (hm : Monotone U)
    (he : p.source.map T = p.source.map U) :
    (∫ x, x*T x ∂p.source) ≤ ∫ x, x*U x ∂p.source :=
  (cross_iff ht hu he).mp (minimum_effort ht hu hm he)

end Refit

end Wits.Gaussian.V13
