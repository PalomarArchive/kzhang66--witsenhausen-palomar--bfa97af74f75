/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.NearActions

@[expose] public section
/- Lemma 2.1, existence and subsequential mean-square convergence of both
   executed actions. No restriction on the sequence of Borel policies. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 1250000
variable (p : Parameters)

theorem extract_descriptions {S h : ℕ → ℝ → ℝ}
    (ha : ∀ n, Admissible p.source (S n) (h n))
    (hc : Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum)) :
    ∃ (k : ℕ → ℕ) (s : ℕ → Bits) (r : Bits), StrictMono k ∧
      Tendsto s atTop (𝓝 r) ∧ p.F r = p.optimum ∧
      (∀ n, p.d (s n) = post (p.source.map (S (k n)))) ∧
      ∀ᵐ w ∂p.source.prod noise,
        Tendsto (fun n => p.regret (s n) (S (k n)) (h (k n)) w) atTop (𝓝 0) := by
  have hz : p.optimum < p.k^2*p.σ^2 :=
    lt_of_lt_of_eq (p.countable_strict p.zero_policy.1 (by simp)) p.zero_policy.2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds hz))
  let l := fun n => n+N
  have hl : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  choose q hq he _ using fun n => p.represented (ha (l n)) (hN (l n) (Nat.le_add_left N n)).le
  obtain ⟨r,_,k,hk,ht⟩ := isCompact_univ.tendsto_subseq (x := q) (fun _ => mem_univ _)
  let i := l ∘ k
  let s := q ∘ k
  have hi : StrictMono i := hl.comp hk
  have hj : Tendsto (fun n => p.cost (S (i n)) (h (i n))) atTop (𝓝 p.optimum) :=
    hc.comp hi.tendsto_atTop
  have hloss (n) := p.row_loss (ha (i n)) (hq (k n))
  have hm : Tendsto (fun n => p.cost (p.T (s n)) (p.d (s n))) atTop (𝓝 p.optimum) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
      (fun n => (hloss n).2.2.1) (fun n => (hloss n).2.2.2.1.trans (hloss n).2.2.2.2)
  have hf : p.F r = p.optimum := tendsto_nhds_unique ((p.objective_cont.tendsto r).comp ht)
    (hm.congr' (.of_forall fun n => (he (k n)).symm))
  have hv (n) := p.regret_integral (ha (i n)) (hq (k n))
  have hu : Tendsto (fun n => ∫ w, p.regret (s n) (S (i n)) (h (i n)) w ∂p.source.prod noise)
      atTop (𝓝 0) := by
    have h0 := hj.sub hm
    rw [sub_self] at h0
    exact h0.congr' (.of_forall fun n => (hv n).2.symm)
  obtain ⟨m,hM,hw⟩ := loss_subseq (fun n => (hv n).1)
    (fun n => p.regret_nn (s n) (S (i n)) (h (i n))) hu
  exact ⟨i ∘ m,s ∘ m,r,hi.comp hM,ht.comp hM.tendsto_atTop,hf,fun n => hq (k (m n)),hw⟩

theorem lemma_2_1_actions {S h : ℕ → ℝ → ℝ}
    (ha : ∀ n, Admissible p.source (S n) (h n))
    (hc : Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum)) :
    ∃ (k : ℕ → ℕ) (r : Bits), StrictMono k ∧ Admissible p.source (p.T r) (p.d r) ∧
      p.cost (p.T r) (p.d r) = p.optimum ∧ p.d r = post (p.source.map (p.T r)) ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => S (k n) x) atTop (𝓝 (p.T r x))) ∧
      Tendsto (fun n => p.mse (S (k n)) (h (k n)) (p.T r) (p.d r)) atTop (𝓝 0) ∧
      ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M →
        |post (p.source.map (S (k n))) y-p.d r y| < ε := by
  obtain ⟨k,s,r,hk,ht,hf,hd,hw⟩ := p.extract_descriptions ha hc
  obtain ⟨had,hu,hl⟩ := p.decoded r
  have ho := le_antisymm (hu.trans hf.le) hl
  obtain ⟨hs,hv⟩ := p.near_pairs (S := S ∘ k) (h := h ∘ k) ht hw
  have hj : Tendsto (fun n => p.cost (S (k n)) (h (k n))) atTop (𝓝 (p.cost (p.T r) (p.d r))) := by
    rw [ho]
    exact hc.comp hk.tendsto_atTop
  refine ⟨k,r,hk,had,ho,p.optimal_receiver ho,hs,
    p.energy_limit (S := S ∘ k) (h := h ∘ k) (fun n => ha (k n)) had hj hv,?_⟩
  intro M ε hε
  filter_upwards [on_compact (f := p.d) p.d_joint ht M ε hε] with n hn
  rw [← hd n]
  exact hn
end Wits.Gaussian.Parameters
