/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainWindow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Trace
variable {p : Parameters} {T S h : ℝ → ℝ}
def share (p : Parameters) (S : ℝ → ℝ) {T : ℝ → ℝ} (c : jumps T) (x : ℝ) :=
  (S ⁻¹' skipped T c.1).indicator (work p S) x

theorem share_int (ha : Admissible p.source S h) (c : jumps T) :
    Integrable (share p S c) :=
  (work_estimate ha).1.indicator (measurableSet_Ioo.preimage ha.sig)

theorem share_nn (ha : Admissible p.source S h) (c : jumps T) (x : ℝ) :
    0 ≤ share p S c x :=
  indicator_nonneg (fun z _ => (work_estimate ha).2.1 z) x

theorem shares_total (ht : T ∈ p.canonical) (ha : Admissible p.source S h) (s : Finset (jumps T)) :
    (∑ c ∈ s, ∫ x, share p S c x) ≤ p.cost S h-p.optimum := by
  classical
  have hi := fun c (_ : c ∈ s) => share_int ha c
  rw [← integral_finsetSum s hi]
  obtain ⟨hw,hn,he⟩ := work_estimate ha
  refine le_trans (integral_mono (integrable_finsetSum s hi) hw ?_) he
  intro x
  dsimp only
  by_cases hex : ∃ c ∈ s, S x ∈ skipped T c.1
  · obtain ⟨c,hc,hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem c hc,share,indicator_of_mem (show x ∈ S ⁻¹' skipped T c.1 from hx)]
    intro d _ hd
    exact indicator_of_notMem (show x ∉ S ⁻¹' skipped T d.1 from
      fun hh => (disjoint_left.mp (disjoint_skips ht hd)) hh hx) _
  push_neg at hex
  rw [Finset.sum_eq_zero (fun i hi => show share p S i x = 0 from
    indicator_of_notMem (show x ∉ S ⁻¹' skipped T i.1 from hex i hi) _)]
  exact hn x

theorem share_lower (ht : T ∈ p.canonical) (c : jumps T)
    {U H : ℕ → ℝ → ℝ} {L : ℕ → ℝ}
    (ha : ∀ n, Admissible p.source (U n) (H n))
    (hs : ∀ n, gain (L n) (U n)) (hl : ∀ n, 0 ≤ L n)
    (ht' : ∀ᵐ x ∂p.source, Tendsto (fun n => U n x) atTop (𝓝 (T x)))
    (hu : Loc2 (fun n => p.excess (p.fit (U n))) (p.excess (p.fit T)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, term p T c - width c*ε ≤ (1+L n)*(∫ x, share p (U n) c x) := by
  obtain ⟨δ,hd,hd'⟩ := local_lower ht c hu he
  obtain ⟨l,r,hlr,hab,hends⟩ := bracket ht c ht' hd
  filter_upwards [hd',hends] with n hn hh
  obtain ⟨hc,hg⟩ := gain_signal (hl n) (hs n)
  have hw := win_cont ht c ε
  have h1 := crossing hc hg hw (win_nn p T c ε) hlr
  apply (le_trans (win_lower ht c ε hh.1 hh.2) h1).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith [hl n])
  rw [intervalIntegral.integral_of_le hlr.le]
  have hi := share_int (ha n) c
  apply le_trans _ (setIntegral_le_integral (s := Ioc l r) hi (.of_forall (share_nn (ha n) c)))
  apply setIntegral_mono_on ((hw.comp hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hi.integrableOn measurableSet_Ioc
  intro x hx
  by_cases hmem : U n x ∈ skipped T c.1
  · have h2 := hn x (U n x) (hab _ (Ioc_subset_Icc_self hx)) (Ioo_subset_Icc_self hmem)
    rw [share,indicator_of_mem (show x ∈ U n ⁻¹' skipped T c.1 from hmem)]
    change window p T c ε (U n x) ≤ work p (U n) x
    rw [window,min_eq_left hmem.2.le,max_eq_right hmem.1.le]
    exact max_le ((work_estimate (ha n)).2.1 x) h2
  change window p T c ε (U n x) ≤ _
  rw [win_out ht c he hmem]
  exact share_nn (ha n) c x

end Wits.Gaussian.Gain
