/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Peak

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

def discontinuities (B : ℝ → ℝ) (r : ℝ) :=
  {x | x ∈ Icc (-r) r ∧ ¬ ContinuousAt B x}

theorem trace_inverse (h : Response p A B) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 x) (hb : Tendsto B l (𝓝 t)) :
    coord p A t = x ∧ state p B t = x ∧ t ∈ closure (range B) := by
  have ht := (analytic h t).continuousAt.tendsto.comp hb
  have hs := h.state_cont.continuousAt.tendsto.comp hb
  have hi : Tendsto (fun v => v) l (𝓝 x) := hl
  refine ⟨tendsto_nhds_unique ht (hi.congr' (.of_forall fun y => (coord_eq h y).symm)),
    tendsto_nhds_unique hs (hi.congr' (.of_forall fun y => (h.state_at y).symm)),
    mem_closure_of_tendsto hb (.of_forall fun y => mem_range_self y)⟩

theorem left_inverse (h : Response p A B) (x : ℝ) :
    coord p A (Function.leftLim B x) = x ∧ state p B (Function.leftLim B x) = x ∧
    Function.leftLim B x ∈ closure (range B) :=
  trace_inverse h nhdsWithin_le_nhds (h.strict.monotone.tendsto_leftLim x)

theorem right_inverse (h : Response p A B) (x : ℝ) :
    coord p A (Function.rightLim B x) = x ∧ state p B (Function.rightLim B x) = x ∧
    Function.rightLim B x ∈ closure (range B) :=
  trace_inverse h nhdsWithin_le_nhds (h.strict.monotone.tendsto_rightLim x)

theorem jump_root (h : Response p A B) (hx : ¬ ContinuousAt B x) :
    ∃ v ∈ Ioo (Function.leftLim B x) (Function.rightLim B x),
      state p B v = x ∧ deriv (coord p A) v = 0 := by
  have h0 : Function.leftLim B x < Function.rightLim B x :=
    lt_of_le_of_ne (h.strict.monotone.leftLim_le_rightLim le_rfl) fun he =>
      hx (h.strict.monotone.continuousAt_iff_leftLim_eq_rightLim.mpr he)
  obtain ⟨hl,hl',_⟩ := left_inverse h x
  obtain ⟨hr,hr',_⟩ := right_inverse h x
  obtain ⟨v,hv,hd⟩ := exists_deriv_eq_zero h0
    (fun v _ => (analytic h v).continuousAt.continuousWithinAt) (hl.trans hr.symm)
  exact ⟨v,hv,le_antisymm ((h.state_mono hv.2.le).trans_eq hr')
    (hl'.symm.le.trans (h.state_mono hv.1.le)),hd⟩

def jumpRadius (p : Parameters) (q r : ℝ) := 2*r + cap p q + rad p q + 1

theorem jump_radius (p : Parameters) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 < jumpRadius p q r := by
  have hc := cap_pos p hq
  have hp := p.hk
  unfold jumpRadius rad
  positivity

end Wits.Gaussian.V14
