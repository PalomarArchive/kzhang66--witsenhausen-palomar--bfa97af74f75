/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Search
variable {p : Parameters} {U H : ℕ → ℝ → ℝ} {L : ℕ → ℝ}

/- The variational bound applies also to approximate minimizers, with
   an arbitrary receiver. No attainment at finite L is required. -/
theorem select_minimum
    (ha : ∀ n, Admissible p.source (U n) (H n)) (hg : ∀ n, gain (L n) (U n))
    (hl : ∀ n, 0 ≤ L n) (hl' : Tendsto L atTop atTop)
    (hu : ∀ T ∈ p.canonical, ∀ b > coeff p T, ∀ᶠ n in atTop,
      L n*(p.cost (U n) (H n)-p.optimum) < b) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧ minimal p T ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      ∀ a < coeff p T, ∀ᶠ n in atTop, a < L (k n)*(p.cost (U (k n)) (H (k n))-p.optimum) := by
  obtain ⟨V,hV⟩ := canonical_exists p
  have hc := close_optimum ha hl' ((hu V hV _ (lt_add_one _)).mono fun _ h => h.le)
  obtain ⟨k,T,hk,ht,he,hw⟩ := lower_subsequence ha hg hl hc
  have hd : ∀ a < coeff p T, ∀ᶠ n in atTop,
      a < L (k n)*(p.cost (U (k n)) (H (k n))-p.optimum) := by
    intro a hav
    obtain ⟨b,hab,hb⟩ := exists_between hav
    have hcost := (hc.comp hk.tendsto_atTop).eventually_lt_const (show p.optimum < p.optimum+(b-a)
      by linarith)
    filter_upwards [hw b hb,hcost] with n h1 h2
    change p.cost (U (k n)) (H (k n)) < _ at h2
    linarith only [h1,h2]
  refine ⟨k,T,hk,⟨ht,?_⟩,he,hd⟩
  intro W hW
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨n,h1,h2⟩ := ((hd _ hb').and (hk.tendsto_atTop.eventually (hu W hW b hb))).exists
  exact not_lt.mpr h1.le h2

theorem from_finite (p : Parameters) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (hi : Tendsto L atTop atTop) :
    ∃ T, minimal p T ∧ ∀ a < coeff p T, ∃ n, a < scaled p (L n) := by
  choose U H ha hg he using fun n => competitor p (hL n) n
  have hu : ∀ T ∈ p.canonical, ∀ b > coeff p T, ∀ᶠ n in atTop,
      L n*(p.cost (U n) (H n)-p.optimum) < b := by
    intro T ht b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    filter_upwards [hi.eventually (upper ht hc), eta_lim.eventually_lt_const (sub_pos.mpr hc')]
      with n h1 h2
    linarith only [he n,h1,h2]
  obtain ⟨k,T,hk,ht,_,hw⟩ := select_minimum ha hg (fun n => by linarith [hL n]) hi hu
  refine ⟨T,ht,?_⟩
  intro a h
  obtain ⟨b,hab,hb⟩ := exists_between h
  obtain ⟨n,hn,hn'⟩ := ((hw b hb).and
    (hk.tendsto_atTop.eventually (eta_lim.eventually_lt_const (sub_pos.mpr hab)))).exists
  exact ⟨k n,by linarith only [hn,hn',he (k n)]⟩

theorem attained (p : Parameters) : ∃ T, minimal p T := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ _))
      tendsto_natCast_atTop_atTop
  obtain ⟨T,ht,_⟩ := from_finite p _ (fun n => by simp) hh
  exact ⟨T,ht⟩

theorem sharp_rate {T : ℝ → ℝ} (ht : minimal p T) :
    Tendsto (scaled p) atTop (𝓝 (coeff p T)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ h => upper ht.1 h⟩
  intro a ha
  by_contra h
  have h1 : ∀ n : ℕ, ∃ L : ℝ, (n:ℝ)+1 ≤ L ∧ ¬ a < scaled p L := by
    intro n
    obtain ⟨L,hb,hc⟩ := ((not_eventually.mp h).and_eventually (eventually_ge_atTop ((n:ℝ)+1))).exists
    exact ⟨L,hc,hb⟩
  choose L hl hh using h1
  have hi : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hl n))
      tendsto_natCast_atTop_atTop
  obtain ⟨W,hw,hv⟩ := from_finite p L (fun n => by linarith [hl n,Nat.cast_nonneg (α := ℝ) n]) hi
  obtain ⟨n,hn⟩ := hv a (ha.trans_le (ht.2 _ hw.1))
  exact hh n hn

end Wits.Gaussian.Gain
