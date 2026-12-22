/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainLocal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Trace
variable {p : Parameters} {T : ℝ → ℝ} {U H : ℕ → ℝ → ℝ} {L : ℕ → ℝ}

theorem finite_prices (ht : T ∈ p.canonical) {a : ℝ} (ha : a < coeff p T) :
    ∃ (s : Finset (jumps T)) (ε : ℝ), 0 < ε ∧
      a < ∑ c ∈ s, (term p T c-width c*ε) := by
  have hh : Tendsto (fun s : Finset (jumps T) => ∑ c ∈ s, term p T c)
      atTop (𝓝 (coeff p T)) := coefficient_series ht
  obtain ⟨s,hs⟩ := (hh.eventually (lt_mem_nhds ha)).exists
  let F := fun t : ℝ => ∑ c ∈ s, (term p T c-width c*t)
  have hc : Continuous F := by unfold F;fun_prop
  have he : a < F 0 := by simpa only [F,mul_zero,sub_zero] using hs
  have hd := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨ε,hε,hε'⟩ := ((hd.eventually (lt_mem_nhds he)).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨s,ε,hε',hε⟩

theorem lower_limit (ht : T ∈ p.canonical)
    (ha : ∀ n, Admissible p.source (U n) (H n))
    (hs : ∀ n, gain (L n) (U n)) (hl : ∀ n, 0 ≤ L n)
    (ht' : ∀ᵐ x ∂p.source, Tendsto (fun n => U n x) atTop (𝓝 (T x)))
    (hu : Loc2 (fun n => p.excess (p.fit (U n))) (p.excess (p.fit T)))
    {a : ℝ} (h : a < coeff p T) :
    ∀ᶠ n in atTop, a < (1+L n)*(p.cost (U n) (H n)-p.optimum) := by
  obtain ⟨s,ε,he,hprice⟩ := finite_prices ht h
  have hh : ∀ᶠ n in atTop, ∀ c ∈ s, term p T c-width c*ε ≤
      (1+L n)*(∫ x, share p (U n) c x) := by
    rw [eventually_all_finset]
    exact fun c _ => share_lower ht c ha hs hl ht' hu he
  filter_upwards [hh] with n hn
  apply hprice.trans_le
  apply le_trans _ (mul_le_mul_of_nonneg_left (shares_total ht (ha n) s) (by linarith [hl n]))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hn

theorem lower_subsequence
    (ha : ∀ n, Admissible p.source (U n) (H n)) (hs : ∀ n, gain (L n) (U n))
    (hl : ∀ n, 0 ≤ L n)
    (hc : Tendsto (fun n => p.cost (U n) (H n)) atTop (𝓝 p.optimum)) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧ T ∈ p.canonical ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      ∀ a < coeff p T, ∀ᶠ n in atTop, a < (1+L (k n))*(p.cost (U (k n)) (H (k n))-p.optimum) := by
  obtain ⟨k,s,r,hk,ht,hf,hd,hw⟩ := p.extract_descriptions ha hc
  have hu := (p.near_pairs (S := U ∘ k) (h := H ∘ k) ht hw).1
  obtain ⟨hr,he⟩ := p.in_canonical hf
  refine ⟨k,p.T r,hk,hr,hu,?_⟩
  intro a hh
  apply lower_limit (U := U ∘ k) (H := H ∘ k) (L := L ∘ k) hr
    (fun n => ha _) (fun n => hs _) (fun n => hl _) hu _ hh
  have he' : (fun n => p.fit ((U ∘ k) n)) = fun n => p.d (s n) := funext fun n => (hd n).symm
  rw [he]
  have hx := p.local_excess (p.local_risk ht).2.2.1
  simp only [Function.comp_apply] at he' ⊢
  have he'' (n) : p.fit (U (k n)) = p.d (s n) := congrFun he' n
  simp_rw [he'']
  exact hx

end Wits.Gaussian.Gain
