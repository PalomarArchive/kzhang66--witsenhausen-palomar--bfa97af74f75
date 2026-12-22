/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideGeometry

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

set_option maxHeartbeats 110000
theorem floor_real : Measurable (fun u : ℝ => (⌊u⌋:ℝ)) := by
  have hf : Measurable (Int.floor : ℝ → ℤ) := by
    apply measurable_to_countable
    intro i
    rw [Int.preimage_floor_singleton]
    exact measurableSet_Ico
  have hc : Measurable (fun i : ℤ => (i:ℝ)) := measurable_of_countable _
  exact hc.comp hf

theorem grid_joint (w : ℝ) : Measurable (fun q : ℝ × ℝ => lattice w q.2 q.1) := by
  have hm : Measurable (fun q : ℝ × ℝ => q.1/w+q.2) :=
    (measurable_fst.div_const w).add measurable_snd
  have he : Measurable (fun q : ℝ × ℝ => (⌊q.1/w+q.2⌋:ℝ)) := floor_real.comp hm
  have hr := ((he.add_const (1/2:ℝ)).sub measurable_snd).const_mul w
  exact hr
theorem grid_fixed (w t : ℝ) : Measurable (lattice w t) := by
  unfold lattice
  have hm : Measurable (fun x : ℝ => x/w+t) :=
    (measurable_id.div_const w).add_const t
  have he : Measurable (fun x : ℝ => (⌊x/w+t⌋:ℝ)) := floor_real.comp hm
  exact ((he.add_const (1/2:ℝ)).sub_const t).const_mul w
end Wits.Gaussian.Wide
