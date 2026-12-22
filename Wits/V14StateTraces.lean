/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14JumpUniform
public import Wits.V14OpenCell
public import Wits.V14BandCum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function

theorem trace_interval (h : Response p A B) (v : ℝ) :
    v ∈ Icc (leftLim B (state p B v)) (rightLim B (state p B v)) := by
  constructor
  · apply le_of_tendsto (h.strict.monotone.tendsto_leftLim _)
    filter_upwards [self_mem_nhdsWithin] with y hy using (h.below hy).le
  · apply ge_of_tendsto (h.strict.monotone.tendsto_rightLim _)
    filter_upwards [self_mem_nhdsWithin] with y hy using (h.above hy).le

theorem trace_between (h : Response p A B) (hl : l < t) :
    rightLim B l < leftLim B t := by
  apply lt_of_not_ge
  intro he
  have hh := h.state_mono he
  rw [(left_inverse h t).2.1,(right_inverse h l).2.1] at hh
  exact not_le.mpr hl hh

theorem interior_state (h : Response p A B) {v : ℝ}
    (hv : v ∈ Ioo (rightLim B l) (leftLim B t)) :
    state p B v ∈ Ioo l t := by
  obtain ⟨h1,h2⟩ := trace_interval h v
  constructor
  · apply lt_of_not_ge
    exact fun he => not_le.mpr hv.1 (h2.trans (h.strict.monotone.rightLim he))
  · apply lt_of_not_ge
    exact fun he => not_le.mpr hv.2 ((h.strict.monotone.leftLim he).trans h1)

theorem continuous_span (h : Response p A B) (hh : ∀ x ∈ Ioo l t, ContinuousAt B x) :
    Icc (rightLim B l) (leftLim B t) ⊆ closure (range B) := by
  intro v hv
  rcases hv.1.eq_or_lt with he|hl
  · exact he ▸ (right_inverse h l).2.2
  rcases hv.2.eq_or_lt with he|hr
  · exact he.symm ▸ (left_inverse h t).2.2
  have hc := h.strict.monotone.continuousAt_iff_leftLim_eq_rightLim.mp
    (hh _ (interior_state h ⟨hl,hr⟩))
  have hz := trace_interval h v
  have he := le_antisymm (hz.2.trans_eq hc.symm) hz.1
  exact he.symm ▸ (left_inverse h _).2.2

end Wits.Gaussian.V14
