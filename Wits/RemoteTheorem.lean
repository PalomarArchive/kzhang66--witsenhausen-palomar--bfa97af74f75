/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteReflect

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {p : Parameters} {T : ℝ → ℝ}
open Trace

theorem canonical_policy (ht : T ∈ p.canonical) : Policy p T (p.fit T) := by
  obtain ⟨_,h2,h3,_⟩ := p.lemma_2_2 ht.1 ht.2.1 ht.2.2
  have hm : ∀ x, Opt (p.k^2) (R (p.fit T)) x (T x) := by
    obtain ⟨r,hr,rfl⟩ := p.canonical_stream ht
    rw [(p.in_canonical hr).2]
    exact fun x => (p.signal_last r x).1
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact ⟨ht.1,ht.2.1,hm,h3,fun y => (post_growth (signal_moment p.source_moment.1 ht.1).2.1 y).trans
    (add_le_add le_rfl h2),rfl⟩

theorem undo_flip {r H : ℝ} (he : across (flipLaw T) r H) :
    across T (-r) H := by
  intro x y hx hy
  have h1 := he (-y) (-x) (by linarith) (by linarith)
  simp only [flipLaw,neg_neg] at h1
  linarith

theorem actual_jump (ht : T ∈ p.canonical) {r H : ℝ} (he : across T r H) :
    H ≤ T r - leftSignal T r := by
  have hm := mono_choice p.Kpos (canonical_policy ht).opt
  have hl : Tendsto T (𝓝[<] r) (𝓝 (leftSignal T r)) := hm.tendsto_nhdsLT r
  apply ge_of_tendsto ((tendsto_const_nhds (x := T r)).sub hl)
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply ge_of_tendsto ((ht.2.2 r).sub_const (T x))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact he x y hx hy

theorem both_sides (ht : T ∈ p.canonical) (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ) :
    ∀ᶠ s : ℝ in atTop,
      (∃ r ∈ Ioo s (2*s), 1.076*rate p*|r| ≤ T r-leftSignal T r) ∧
      (∃ r ∈ Ioo (-2*s) (-s), 1.076*rate p*|r| ≤ T r-leftSignal T r) := by
  have hd : rate p ≤ 0.0402 := (Tail.range_sigma hs).2
  have hp := canonical_policy ht
  filter_upwards [eventually_gt_atTop (0:ℝ),positive_side hp hk hd,
    positive_side (reflect_policy hp) hk hd] with s hs' h1 h2
  obtain ⟨r,hr,he⟩ := h1
  obtain ⟨w,hw,hf⟩ := h2
  exact ⟨⟨r,hr,by rw [abs_of_pos (hs'.trans hr.1)];exact actual_jump ht he⟩,
    ⟨-w,⟨by linarith [hw.2],by linarith [hw.1]⟩,by
      rw [abs_neg,abs_of_pos (hs'.trans hw.1)];exact actual_jump ht (undo_flip hf)⟩⟩

theorem theorem_3_2 (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ) (ht : T ∈ p.canonical) :
    ∀ᶠ s : ℝ in atTop,
      (∃ r ∈ Ioo s (2*s), 1.075/p.σ^2*|r| < T r-leftSignal T r) ∧
      (∃ r ∈ Ioo (-2*s) (-s), 1.075/p.σ^2*|r| < T r-leftSignal T r) := by
  have hw (r : ℝ) (hr : r ≠ 0) : 1.075/p.σ^2*|r| < 1.076*rate p*|r| := by
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hr)
    rw [rate,← mul_div_assoc,mul_one]
    exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos p.hs)
  filter_upwards [eventually_gt_atTop (0:ℝ),both_sides ht hk hs] with s hs' h
  obtain ⟨⟨r,hr,ht'⟩,⟨w,hw',ht''⟩⟩ := h
  exact ⟨⟨r,hr,(hw r (by linarith [hr.1])).trans_le ht'⟩,
    ⟨w,hw',(hw w (by linarith [hw'.2])).trans_le ht''⟩⟩
end Wits.Gaussian.Remote
