/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Support

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
open Dual

theorem closed_support (μ : Measure ℝ) : IsClosed {v | supports μ v} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ supports μ x at hx
  unfold supports at hx
  push_neg at hx
  obtain ⟨U,hu,hx,hz⟩ := hx
  exact mem_of_superset (hu.mem_nhds hx) (fun _ h => fun h' => h' U hu h hz)

/- A maximum over the support avoids any restriction on the number of gaps. -/
theorem aggregate {μ : Measure ℝ} {a b : ℝ} {G : ℝ → ℝ}
    (hab : a < b) (ha : supports μ a) (hb : supports μ b) (hc : Continuous G)
    (hd : ∀ x ∈ Icc a b, supports μ x → ∃ d ≤ (0:ℝ), HasDerivAt G d x)
    (hg : ∀ l w, a ≤ l → w ≤ b → boundedGap μ l w → G w ≤ G l) :
    G b ≤ G a := by
  by_contra! h
  let t := (G b-G a)/(2*(b-a))
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  let F := fun z => G z-t*z
  have he : F a < F b := by
    have hh : t*(2*(b-a)) = G b-G a := div_mul_cancel₀ _ (by linarith)
    unfold F;linarith
  have hcomp (y : ℝ) := (isCompact_Icc (a := a) (b := y)).inter_right (closed_support μ)
  obtain ⟨w,⟨hw,hs⟩,hm⟩ := (hcomp b).exists_isMaxOn ⟨b,⟨hab.le,le_rfl⟩,hb⟩
    (show Continuous F by unfold F;fun_prop).continuousOn
  have hw' : F a < F w := he.trans_le (hm (show b ∈ _ from ⟨⟨hab.le,le_rfl⟩,hb⟩))
  have haw : a < w := hw.1.lt_of_ne (by intro e;rw [e] at hw';exact lt_irrefl _ hw')
  obtain ⟨d,hd',hdw⟩ := hd w hw hs
  have hf : HasDerivAt F (d-t) w := by
    simpa using! hdw.sub ((hasDerivAt_id' w).const_mul t)
  have hf' : ∀ᶠ x in 𝓝[<] w, F w < F x := by
    have ht' := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE _)
    filter_upwards [ht'.eventually (gt_mem_nhds (show d-t < 0 by linarith)),
      self_mem_nhdsWithin] with x hx hx'
    change x < w at hx'
    rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr hx'),zero_mul] at hx
    exact sub_pos.mp hx
  obtain ⟨c,hc',hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hf'
  let z := max c a
  have haz : a ≤ z := le_max_right _ _
  have hzw : z < w := max_lt hc' haw
  obtain ⟨l,⟨hl,hl'⟩,hmax⟩ := (hcomp z).exists_isMaxOn ⟨a,⟨le_rfl,haz⟩,ha⟩
    continuous_id.continuousOn
  have hlw := hl.2.trans_lt hzw
  have hg' : boundedGap μ l w := by
    refine ⟨hlw,hl',hs,?_⟩
    intro x hx hx'
    have hax := hl.1.trans hx.1.le
    rcases le_or_gt x z with hz|hz
    · exact not_le.mpr hx.1 (hmax (show x ∈ _ from ⟨⟨hax,hz⟩,hx'⟩))
    exact not_le.mpr (show F w < F x from hsub ⟨(le_max_left _ _).trans_lt hz,hx.2⟩)
      (hm (show x ∈ _ from ⟨⟨hax,hx.2.le.trans hw.2⟩,hx'⟩))
  have hfl : F l ≤ F w := hm (show l ∈ _ from ⟨⟨hl.1,hlw.le.trans hw.2⟩,hl'⟩)
  unfold F at hfl
  linarith only [hfl,hg l w hl.1 hw.2 hg',mul_lt_mul_of_pos_left hlw ht]

end Wits.Gaussian.Central
