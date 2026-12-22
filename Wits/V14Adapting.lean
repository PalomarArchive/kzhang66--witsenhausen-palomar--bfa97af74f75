/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14UniformCut
public import Wits.V14TruncatedWeight
public import Wits.GainUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}

variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}

theorem cut_on_sequence (ht : p.T r ∈ p.canonical) (hq : Tendsto q atTop (𝓝 r))
    (hd : ∀ n, p.d (q n) = p.fit (U n))
    (hc : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ clear (p.T r))
    {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ γ > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ u v : ℝ,
      Opt (p.k^2) (R (p.fit (U n))) x u →
      (1-ε)*priceOn p (p.T r) K * min ((v-u)^2) (γ^2) ≤
        dens p x * p.excess (p.fit (U n)) x v := by
  obtain ⟨h0,hA⟩ := price_slack p hne hk he
  obtain ⟨γ,hγ,h⟩ := common_radius ht hc hk h0 hA
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hq.eventually h] with n hn
  intro x hx u v
  rw [← hd,← gap_as_excess]
  exact hn x hx u v

/-- (D.6) for an adapting sequence. The same extracted subsequence works
    on all compact regular sets and for every positive slack below one. -/
theorem equation_D6 (ha : ∀ n, Admissible p.source (U n) (H n))
    (hc : Tendsto (fun n => p.cost (U n) (H n)) atTop (𝓝 p.optimum)) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧ T ∈ p.canonical ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      (∀ n, (∫ x, dens p x * p.excess (p.fit (U (k n))) x (U (k n) x)) ≤
          p.cost (U (k n)) (H (k n)) - p.optimum) ∧
      ∀ I : Set ℝ, IsCompact I → I.Nonempty → I ⊆ clear T →
      ∀ ε ∈ Ioo (0:ℝ) 1, ∃ γ > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ I, ∀ u v : ℝ,
        Opt (p.k^2) (R (p.fit (U (k n)))) x u →
        (1-ε)*priceOn p T I * min ((v-u)^2) (γ^2) ≤
          dens p x * p.excess (p.fit (U (k n))) x v := by
  obtain ⟨k,q,r,hk,hq,hf,hd,hw⟩ := p.extract_descriptions ha hc
  have ht := (p.in_canonical hf).1
  have hu := (p.near_pairs (S := U ∘ k) (h := H ∘ k) hq hw).1
  refine ⟨k,p.T r,hk,ht,hu,fun n => (excess_lower (ha _) (s := q n) (hd n)).2,?_⟩
  intro I hI hn hi ε he
  exact cut_on_sequence (U := U ∘ k) ht hq hd hI hn hi he

theorem fourth_excess_limit (ha : ∀ n, Admissible p.source (U n) (H n))
    {C : ℝ} (h : ∀ᶠ n : ℕ in atTop, (n:ℝ)^4*(p.cost (U n) (H n) - p.optimum) ≤ C) :
    Tendsto (fun n => p.cost (U n) (H n)) atTop (𝓝 p.optimum) :=
  Gain.close_optimum (L := fun n => (n:ℝ)^4) ha
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop) h

end Wits.Gaussian.V14
