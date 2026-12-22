/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainStrict
public import Wits.GainWork

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Trace
variable {p : Parameters} {T : ℝ → ℝ}

def width {T : ℝ → ℝ} (c : jumps T) := T c.1 - leftSignal T c.1
def window (p : Parameters) (T : ℝ → ℝ) (c : jumps T) (ε v : ℝ) :=
  max 0 (charge p T c.1 (max (leftSignal T c.1) (min v (T c.1)))-ε)

theorem win_nn (p : Parameters) (T : ℝ → ℝ) (c : jumps T) (ε v : ℝ) :
    0 ≤ window p T c ε v := le_max_left _ _

theorem win_cont (ht : T ∈ p.canonical) (c : jumps T) (ε : ℝ) :
    Continuous (window p T c ε) := by
  have hh := section_cont ht c.1
  unfold window;fun_prop

theorem win_out (ht : T ∈ p.canonical) (c : jumps T) {ε v : ℝ}
    (he : 0 < ε) (hv : v ∉ skipped T c.1) : window p T c ε v = 0 := by
  have hx : leftSignal T c.1 < T c.1 := c.2
  unfold window
  apply max_eq_left
  rcases le_or_gt v (leftSignal T c.1) with h|h
  · rw [min_eq_left (h.trans hx.le),max_eq_left h,(endpoint_zero ht c.1).1]
    linarith
  have h1 := le_of_not_gt (fun h2 => hv ⟨h,h2⟩ : ¬ v < T c.1)
  rw [min_eq_right h1,max_eq_right hx.le,(endpoint_zero ht c.1).2]
  linarith

theorem win_lower (ht : T ∈ p.canonical) (c : jumps T) {a b : ℝ} (ε : ℝ)
    (ha : a ≤ leftSignal T c.1) (hb : T c.1 ≤ b) :
    term p T c-width c*ε ≤ ∫ v in a..b, window p T c ε v := by
  have hw := win_cont ht c ε
  have hx : leftSignal T c.1 < T c.1 := c.2
  apply le_trans _ (intervalIntegral.integral_mono_interval ha hx.le hb
    (.of_forall (win_nn p T c ε)) (hw.intervalIntegrable _ _))
  rw [piece ht c,width,← smul_eq_mul,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub ((section_cont ht _).intervalIntegrable _ _) intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on hx.le
    (((section_cont ht _).sub continuous_const).intervalIntegrable _ _) (hw.intervalIntegrable _ _)
  intro x hv
  rw [window,min_eq_left hv.2,max_eq_right hv.1]
  exact le_max_right _ _

theorem bracket (ht : T ∈ p.canonical) (c : jumps T)
    {U : ℕ → ℝ → ℝ} (hu : ∀ᵐ x ∂p.source, Tendsto (fun n => U n x) atTop (𝓝 (T x)))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ l r, l < r ∧ (∀ x ∈ Icc l r, |x-c.1| < δ) ∧
      ∀ᶠ n in atTop, U n l ≤ leftSignal T c.1 ∧ T c.1 ≤ U n r := by
  have hf (a b : ℝ) (hab : a < b) : ∃ x ∈ Ioo a b, Tendsto (fun n => U n x) atTop (𝓝 (T x)) := by
    have hw : ∀ᶠ y in 𝓝[>] a, y ∈ Ioo a b := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with y h1 h2
      exact ⟨h1,h2⟩
    obtain ⟨x,hx,he⟩ := ((p.freq_right hu a).and_eventually hw).exists
    exact ⟨x,he,hx⟩
  obtain ⟨l,hl,h1⟩ := hf (c.1-δ) c.1 (by linarith)
  obtain ⟨r,hr,h2⟩ := hf c.1 (c.1+δ) (by linarith)
  have hm := (target ht).inc
  obtain ⟨z,hz,hz'⟩ := exists_between hl.2
  have hl' : T l < leftSignal T c.1 :=
    (hm hz).trans_le (le_csSup (hm.monotone.map_bddAbove bddAbove_Iio) ⟨_,hz',rfl⟩)
  refine ⟨l,r,hl.2.trans hr.1,?_,?_⟩
  · intro x h
    exact abs_lt.mpr ⟨by linarith [hl.1,h.1],by linarith [hr.2,h.2]⟩
  filter_upwards [h1.eventually_lt_const hl',h2.eventually_const_lt (hm hr.1)] with n hn hn'
  exact ⟨hn.le,hn'.le⟩

end Wits.Gaussian.Gain
