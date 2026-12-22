/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotWeight

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

def db (p : Parameters) (B : ℝ → ℝ) : Measure ℝ := volume.map (state p B)

theorem inverse_eq (h : Response p A B) (v x : ℝ) :
    state p B v ≤ x ↔ v ≤ B x := by
  constructor
  · intro hh
    by_contra! hn
    have hl := (right_continuous p.Kpos h.smooth h.best x).eventually (gt_mem_nhds hn)
    obtain ⟨y,hy,hxy⟩ := (hl.and (show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin)).exists
    exact (not_lt.mpr (h.above (hh.trans_lt hxy)).le) hy
  intro hv
  exact (h.state_mono hv).trans_eq (h.state_at x)

theorem increment (h : Response p A B) (a b : ℝ) :
    db p B (Ioc a b) = ENNReal.ofReal (B b-B a) := by
  have he : state p B ⁻¹' Ioc a b = Ioc (B a) (B b) := by
    ext v
    simp only [mem_preimage,mem_Ioc,←not_le,inverse_eq h v b,inverse_eq h v a]
  rw [db,Measure.map_apply h.state_cont.measurable measurableSet_Ioc,he,Real.volume_Ioc]

theorem total_weight (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M) :
    Integrable (decay p) (db p B) ∧
    (∫ v, decay p v ∂db p B) ≤ 4*p.σ*Real.sqrt (3*Real.pi/2)+2*cap p M := by
  have hh : Measurable (decay p) := by unfold decay;fun_prop
  rw [db,integral_map h.state_cont.measurable.aemeasurable hh.aestronglyMeasurable,
    integrable_map_measure hh.aestronglyMeasurable h.state_cont.measurable.aemeasurable]
  exact inverse_integral h hm
end Knots

end Wits.Gaussian.V13
