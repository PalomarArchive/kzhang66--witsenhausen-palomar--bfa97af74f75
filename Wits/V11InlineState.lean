/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineGrowth
public import Wits.V11Crossing
public import Wits.Support
public import Wits.CentralDensity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
def state (p : Parameters) (T : ℝ → ℝ) :=
    inverseState (p.k^2) (R (p.fit T))

theorem recover_support (ht : T ∈ p.canonical) (hv : supports (p.source.map T) y) :
    Opt (p.k^2) (R (p.fit T)) (state p T y) y := by
  obtain ⟨ha,hl,hm⟩ := canonical_data ht
  have hc : Continuous (R (p.fit T)) :=
    continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
  have hd : Continuous (state p T) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_state _ ha z).continuousAt
  let r := row (p.k^2) (R (p.fit T))
  intro w
  by_contra! hh
  let U := {z | r (state p T z) w < r (state p T z) z}
  have hu : IsOpen U := isOpen_lt (by unfold r row;fun_prop) (by unfold r row;fun_prop)
  apply hv U hu hh
  rw [Measure.map_apply hm.monotone.measurable hu.measurableSet]
  have he : T ⁻¹' U = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro x hx
    change r (state p T (T x)) w < r (state p T (T x)) (T x) at hx
    rw [state,inverse_state p.Kpos ha (hl x).1] at hx
    exact not_lt_of_ge ((hl x).1 w) hx
  rw [he,measure_empty]

theorem analytic_recovery (ht : T ∈ p.canonical) (y : ℝ) :
    AnalyticAt ℝ (state p T) y ∧
    state p T y = deriv (H (p.k^2) (R (p.fit T))) y / (2*p.k^2) ∧ state p T (T y) = y := by
  obtain ⟨ha,hl,_⟩ := canonical_data ht
  refine ⟨analytic_state _ ha _,?_,inverse_state p.Kpos ha (hl y).1⟩
  have hh : deriv (fun v => p.k^2*v^2+R (p.fit T) v) y = _ :=
    ((((hasDerivAt_id' y).pow 2).const_mul (p.k^2)).add (ha y).differentiableAt.hasDerivAt).deriv
  unfold state inverseState H
  rw [hh]
  have := p.Kpos
  have hk0 := p.hk
  norm_num
  field_simp

theorem threshold (ht : T ∈ p.canonical) (hv : supports (p.source.map T) y)
    (hx : x ≠ state p T y) : T x ≤ y ↔ x ≤ state p T y := by
  obtain ⟨ha,hl,_⟩ := canonical_data ht
  have hy := recover_support ht hv
  rcases lt_or_gt_of_ne hx with h|h
  · exact iff_of_true (ordered p.Kpos h (hl x).1 hy) h.le
  refine iff_of_false (fun h' => ?_) (not_le.mpr h)
  have he := le_antisymm h' (ordered p.Kpos h hy (hl x).1)
  apply hx
  rw [← he]
  exact (inverse_state p.Kpos ha (hl x).1).symm

theorem state_mono (ht : T ∈ p.canonical) (ha : supports (p.source.map T) a)
    (hb : supports (p.source.map T) b) (hab : a ≤ b) : state p T a ≤ state p T b := by
  rcases hab.eq_or_lt with e|h
  · rw [e]
  exact le_of_not_gt fun h' => not_le.mpr h (ordered p.Kpos h' (recover_support ht hb)
    (recover_support ht ha))
end Inline

end Wits.Gaussian.V11
