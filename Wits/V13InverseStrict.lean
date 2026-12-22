/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseBound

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

theorem occupied (h : Response p A B) (hab : a < b) (ho : Icc a b ⊆ closure (range B)) :
    Cell p A B a b := by
  refine ⟨h,hab,ho,?_⟩
  have he : ∀ v ∈ Icc a b, coord p A v = state p B v := fun _ hv => (on_piece h (ho hv)).1
  rw [he a (left_mem_Icc.mpr hab.le),he b (right_mem_Icc.mpr hab.le)]
  apply lt_of_le_of_ne (h.state_mono hab.le)
  intro hh
  have hg : AnalyticOnNhd ℝ (coord p A) univ := fun v _ => analytic h v
  have hf : ∃ᶠ v in 𝓝[≠] a, coord p A v = state p B a := by
    intro hn
    obtain ⟨t,ht,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsGT_le_nhdsNE _ hn)
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min ht hab)
    obtain ⟨ht',hb⟩ := lt_min_iff.mp hu'
    apply hs ⟨hu,ht'⟩
    rw [he _ ⟨hu.le,hb.le⟩]
    exact le_antisymm ((h.state_mono hb.le).trans_eq hh.symm) (h.state_mono hu.le)
  have hid : coord p A = (fun _ => state p B a) := hg.eq_of_frequently_eq analyticOnNhd_const hf
  have ha := coord_eq h (state p B a+1)
  rw [hid] at ha
  linarith

theorem occupied_strict (h : Response p A B) (ho : Icc a b ⊆ closure (range B)) :
    StrictMonoOn (coord p A) (Icc a b) := by
  intro x hx y hy hxy
  exact (occupied h hxy ((Icc_subset_Icc hx.1 hy.2).trans ho)).inc

theorem input_bounds (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q) :
    (∀ x, |B x| ≤ 2*|x|+cap p q) ∧ (∀ x, coord p A (B x) = x) ∧
    (∀ y, |p.fit A y| ≤ 2*|y|+q) ∧ StrictMono B := by
  refine ⟨row_cap h hm,coord_eq h,?_,h.strict⟩
  intro y
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  have ht := post_growth (signal_moment p.source_moment.1 (fit_ok h.input)).2.1 y
  rw [integral_map h.input.1.aemeasurable
    (show Measurable (fun v : ℝ => v^2) by fun_prop).aestronglyMeasurable] at ht
  exact ht.trans (by gcongr)
end Inverse

end Wits.Gaussian.V13
