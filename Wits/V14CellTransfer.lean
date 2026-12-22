/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CellLower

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

theorem adaptive_cell (hc : IsCompact K) (ht : ContinuousOn T K)
    (hu : uniform_two B T K) (hb : 0 < b) (he : ε ∈ Ioo (0:ℝ) 1)
    (hA : 0 ≤ A) (hg : 0 < γ)
    (hh : (∀ x ∈ K, b ≤ deriv (deriv T) x) ∨
           (∀ x ∈ K, deriv (deriv T) x ≤ -b))
    (hcut : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : ℝ, A*min ((v-B n x)^2) (γ^2) ≤
      dens p x * p.excess (p.fit (U n)) x v)
    (hi : ∀ n, Integrable (fun x => dens p x * p.excess (p.fit (U n)) x (U n x))) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ c ℓ u v : ℝ, 0 < ℓ → ℓ ≤ δ →
      (∀ z ∈ span ℓ, c+z ∈ K) →
      (∀ᵐ z ∂volume.restrict (span ℓ), U n (c+z) = u+v*z) →
      A * (((1-ε)*b)^2*ℓ^5/720) ≤ ∫ x in Icc (c-ℓ/2) (c+ℓ/2),
        dens p x * p.excess (p.fit (U n)) x (U n x) := by
  obtain ⟨δ,hδ,hd⟩ := uniform_width hc ht hu hg ((1-ε)*b)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,curvature_transfer hu hb he.1 hh,hcut] with n hD hq hf
  intro c ℓ u v hℓ hℓ' hI heq
  obtain ⟨hana,hosc,hshort⟩ := hD c ℓ hℓ hℓ' hI
  have hS := translated_regular hℓ hana
  refine integrate_cell hS hA (mul_pos (sub_pos.mpr he.2) hb).le hg ?curv hosc hshort u v c (hi n) ?compare
  case compare =>
    filter_upwards [ae_restrict_mem (show MeasurableSet (span ℓ) from measurableSet_Icc),heq]
      with z hz he'
    have hu := hf (c+z) (hI z hz) (U n (c+z))
    change A*min ((B n (c+z) - (u+v*z))^2) (γ^2) ≤ _
    rw [← he',sub_sq_comm]
    exact hu
  case curv =>
    rcases hq with h|h
    · exact .inl fun z hz => h _ (hI z hz)
    · exact .inr fun z hz => h _ (hI z hz)

theorem local_affine_bound (ht : p.T r ∈ p.canonical) (hq : Tendsto q atTop (𝓝 r))
    (ha : ∀ n, Admissible p.source (U n) (H n)) (hd : ∀ n, p.d (q n) = p.fit (U n))
    (hc : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ clear (p.T r))
    (hb : 0 < b) (he : ε ∈ Ioo (0:ℝ) 1)
    (hh : (∀ x ∈ K, b ≤ deriv (deriv (p.T r)) x) ∨
           (∀ x ∈ K, deriv (deriv (p.T r)) x ≤ -b)) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ c ℓ u v : ℝ, 0 < ℓ → ℓ ≤ δ →
      (∀ z ∈ span ℓ, c+z ∈ K) →
      (∀ᵐ z ∂volume.restrict (span ℓ), U n (c+z) = u+v*z) →
      (1-ε)^3 * priceOn p (p.T r) K * b^2 * ℓ^5 / 720 ≤
        ∫ x in Icc (c-ℓ/2) (c+ℓ/2), dens p x * p.excess (p.fit (U n)) x (U n x) := by
  obtain ⟨γ,hγ,hg⟩ := cut_on_sequence ht hq hd hc hne hk he
  have hi := fun n => (excess_lower (ha n) (hd n)).1
  have hB := branch_uniform ht hq hc hk
  have htc : ContinuousOn (p.T r) K := fun _ hx =>
    (hk hx).1.continuousAt.continuousWithinAt
  obtain ⟨δ,hδ,hf⟩ := adaptive_cell hc htc hB hb he (price_slack p hne hk he).1 hγ hh
    (hg.mono fun n hn x hx v => hn x hx (p.T (q n) x) v
      (by rw [← hd];exact (p.signal_last _ _).1)) hi
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hf] with n hn
  intro c ℓ u v hl hl' h1 h2
  exact le_trans (le_of_eq (by ring)) (hn c ℓ u v hl hl' h1 h2)

end Wits.Gaussian.V14
