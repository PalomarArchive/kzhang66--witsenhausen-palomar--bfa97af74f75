/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CurvatureInf
public import Wits.V14CompactFit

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
open V13.Design
variable {c b ε γ ℓ : ℝ} {f g T : ℝ → ℝ} {B : ℕ → ℝ → ℝ}

def lost (p : Parameters) (S : ℝ → ℝ) (x : ℝ) :=
  dens p x * p.excess (p.fit S) x (S x)

def cellRate (p : Parameters) (T : ℝ → ℝ) (K : Set ℝ) (ε : ℝ) :=
  (1-ε)^3 * priceOn p T K * curvatureFloor T K^2 / 720

def shortBound (p : Parameters) (T S : ℝ → ℝ) (K : Set ℝ) (ε δ : ℝ) :=
  ∀ c ℓ u v : ℝ, 0 < ℓ → ℓ ≤ δ →
    (∀ z ∈ span ℓ, c+z ∈ K) →
    (∀ᵐ z ∂volume.restrict (span ℓ), S (c+z) = u+v*z) →
    cellRate p T K ε * ℓ^5 ≤ ∫ x in Icc (c-ℓ/2) (c+ℓ/2), lost p S x

theorem lower_cells (ha : ∀ n, Admissible p.source (U n) (H n))
    (h : Tendsto (fun n => p.cost (U n) (H n)) atTop (𝓝 p.optimum)) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧ T ∈ p.canonical ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      (∀ n, Integrable (lost p (U (k n))) ∧ (∀ x, 0 ≤ lost p (U (k n)) x) ∧
      (∫ x, lost p (U (k n)) x) ≤ p.cost (U (k n)) (H (k n)) - p.optimum) ∧
      ∀ I : Set ℝ, IsCompact I → I.Nonempty → IsPreconnected I →
        I ⊆ clear T → 0 < curvatureFloor T I → ∀ ε ∈ Ioo (0:ℝ) 1,
        ∃ δ > (0:ℝ), ∀ᶠ n in atTop, shortBound p T (U (k n)) I ε δ := by
  obtain ⟨k,q,r,hk,hq,hf,hd,hw⟩ := p.extract_descriptions ha h
  have ht := (p.in_canonical hf).1
  have hu := (p.near_pairs (S := U ∘ k) (h := H ∘ k) hq hw).1
  refine ⟨k,p.T r,hk,ht,hu,?_,?_⟩
  · intro n
    have he := gap_estimate (ha (k n)) (.inl (hd n))
    simp_rw [gap_as_excess,hd n] at he
    exact he
  intro I hI hn hc hi hb ε he
  obtain ⟨δ,hδ,hb'⟩ := local_affine_bound (U := U ∘ k) (H := H ∘ k) ht hq
    (fun i => ha (k i)) hd hI hn hi hb he (sign_from_inf hc hi hb)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb'] with n hh
  intro c ℓ u v h1 h2 h3 h4
  unfold cellRate lost
  exact le_trans (le_of_eq (by ring)) (hh c ℓ u v h1 h2 h3 h4)

end Wits.Gaussian.V14
