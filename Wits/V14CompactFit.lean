/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14MovingBranch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
open V11
variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}

/-- Convergence of the risk derivatives through order three at moving points, the
    selected best responses through order two, and (D.6) for the same fit. -/
theorem fitted_subsequence (ha : ∀ n, Admissible p.source (U n) (H n))
    {C : ℝ} (h : ∀ᶠ n : ℕ in atTop, (n:ℝ)^4*(p.cost (U n) (H n) - p.optimum) ≤ C) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ) (B : ℕ → ℝ → ℝ), StrictMono k ∧ T ∈ p.canonical ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      Rows (p.k^2) (fun n => R (p.fit (U (k n)))) (R (p.fit T)) ∧
      (∀ n x, Last (p.k^2) (R (p.fit (U (k n)))) x (B n x)) ∧
      ∀ I : Set ℝ, IsCompact I → I.Nonempty → I ⊆ clear T →
      uniform_two B T I ∧
      ∀ ε ∈ Ioo (0:ℝ) 1, ∃ γ > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ I, ∀ v : ℝ,
        (1-ε)*priceOn p T I * min ((v-B n x)^2) (γ^2) ≤
          dens p x * p.excess (p.fit (U (k n))) x v := by
  obtain ⟨k,q,r,hk,hq,hf,hd,hw⟩ := p.extract_descriptions ha (fourth_excess_limit ha h)
  obtain ⟨ht,hr⟩ := p.in_canonical hf
  have hu := (p.near_pairs (S := U ∘ k) (h := H ∘ k) hq hw).1
  have he (n) : p.fit (U (k n)) = p.d (q n) := (hd n).symm
  have hl (n) (x) : Last (p.k^2) (R (p.fit (U (k n)))) x (p.T (q n) x) := by
    rw [he]
    exact p.signal_last _ _
  refine ⟨k,p.T r,fun n => p.T (q n),hk,ht,hu,?_,hl,?_⟩
  · simp_rw [he,hr]
    exact analytic_rows p hq
  intro I hI hn hi
  refine ⟨branch_uniform ht hq hI hi,?_⟩
  intro ε hε
  obtain ⟨γ,hγ,hh⟩ := cut_on_sequence (U := U ∘ k) ht hq hd hI hn hi hε
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hh] with n h'
  exact fun x hx v => h' x hx _ v (hl n x).1

end Wits.Gaussian.V14
