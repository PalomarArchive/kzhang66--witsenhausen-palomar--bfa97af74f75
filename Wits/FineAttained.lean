/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {U H : ℕ → ℝ → ℝ} {L : ℕ → ℕ} {V : ℝ → ℝ}

def minimal (p : Parameters) (T : ℝ → ℝ) :=
  T ∈ p.canonical ∧ ∀ V ∈ p.canonical, A p T ≤ A p V

theorem take_limit
    (ha : ∀ n, Admissible p.source (U n) (H n)) (hg : ∀ n, levels (L n) (U n))
    (hl : Tendsto L atTop atTop)
    (hu : ∀ T ∈ p.canonical, ∀ b > A p T, ∀ᶠ n in atTop, priced p L U H n < b) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧ minimal p T ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      ∀ a < A p T, ∀ᶠ n in atTop, a < priced p L U H (k n) := by
  obtain ⟨V,hV⟩ := Gain.canonical_exists p
  have hi : Tendsto (fun n => (L n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hl)
  have hc := Gain.close_optimum ha hi ((hu V hV _ (lt_add_one _)).mono fun _ h => h.le)
  obtain ⟨k,s,r,hk,ht,hf,hd,hw⟩ := p.extract_descriptions ha hc
  have he := (p.near_pairs (S := U ∘ k) (h := H ∘ k) ht hw).1
  have hr := (p.in_canonical hf).1
  have hb : ∀ a < A p (p.T r), ∀ᶠ n in atTop, a < priced p L U H (k n) := by
    intro a hav
    exact sharp_lower (U := U ∘ k) (D := H ∘ k) (L := L ∘ k) hr (hl.comp hk.tendsto_atTop)
      ht (fun n => ha _) (fun n => hg _) (fun n => .inl (hd n)) hav
  refine ⟨k,p.T r,hk,⟨hr,?_⟩,he,hb⟩
  intro W hW
  apply le_of_not_gt
  intro h
  obtain ⟨b,hb',hb''⟩ := exists_between h
  obtain ⟨n,h1,h2⟩ := ((hb _ hb'').and (hk.tendsto_atTop.eventually (hu W hW b hb'))).exists
  exact not_lt.mpr h1.le h2

theorem subsequence (p : Parameters) (L : ℕ → ℕ) (hL : ∀ n, 1 ≤ L n)
    (hi : Tendsto L atTop atTop) :
    ∃ T, minimal p T ∧ ∀ a < A p T, ∃ n, a < scaled p (L n) := by
  choose U H ha hg he using fun n => competitor p (hL n) n
  have hu : ∀ T ∈ p.canonical, ∀ b > A p T, ∀ᶠ n in atTop, priced p L U H n < b := by
    intro T ht b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    filter_upwards [hi.eventually (upper ht hc), eta_lim.eventually_lt_const (sub_pos.mpr hc')]
      with n h1 h2
    unfold priced
    linarith only [he n,h1,h2]
  obtain ⟨k,T,hk,ht,_,hw⟩ := take_limit ha hg hi hu
  refine ⟨T,ht,?_⟩
  intro a h
  obtain ⟨b,hab,hb⟩ := exists_between h
  obtain ⟨n,hn,hn'⟩ := ((hw b hb).and
    (hk.tendsto_atTop.eventually (eta_lim.eventually_lt_const (sub_pos.mpr hab)))).exists
  unfold priced at hn
  exact ⟨k n,by linarith only [hn,hn',he (k n)]⟩

theorem attained (p : Parameters) : ∃ T, minimal p T := by
  obtain ⟨T,ht,_⟩ := subsequence p (fun n => n+1) (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1)
  exact ⟨T,ht⟩

theorem sharp_rate (ht : minimal p T) : Tendsto (scaled p) atTop (𝓝 (A p T)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ h => upper ht.1 h⟩
  intro a ha
  by_contra h
  have h1 : ∀ n : ℕ, ∃ L : ℕ, n+1 ≤ L ∧ ¬ a < scaled p L := by
    intro n
    obtain ⟨L,hb,hc⟩ := ((not_eventually.mp h).and_eventually (eventually_ge_atTop (n+1))).exists
    exact ⟨L,hc,hb⟩
  choose L hl hh using h1
  have hi : Tendsto L atTop atTop := tendsto_atTop_mono hl (tendsto_add_atTop_nat 1)
  obtain ⟨W,hw,hv⟩ := subsequence p L (fun n => by have := hl n;omega) hi
  obtain ⟨n,hn⟩ := hv a (ha.trans_le (ht.2 _ hw.1))
  exact hh n hn

end Wits.Gaussian.Fine
