/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinSaving

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}
/- The one- or two-endpoint variant, also allowing the empty constraint. -/
theorem endpoint_variant (H : Branch p a b) (he : E ⊆ {a,b}) :
    (∀ n : ℕ, 0 < n → ∃ M : Mesh a b n, H.graded M ∧ ∃! P, H.pinned E M P) ∧
    (∀ (L : ℕ → ℕ) (M : ∀ n, Mesh a b (L n)) (P : ℕ → ℝ → ℝ),
      Tendsto L atTop atTop → (∀ n, H.graded (M n)) → (∀ n, H.pinned E (M n) (P n)) →
      (∀ n, Admissible p.source (P n) (p.fit H.T) ∧ Admissible p.source (P n) (p.fit (P n))) ∧
      (∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |P n x-H.T x| ≤ C/(L n:ℝ)^2) ∧
      Tendsto (fun n => (L n:ℝ)^4*(reduced p (P n) - reduced p H.T)) atTop
        (𝓝 ((∫ x in Icc a b, H.w x*H.q x^2/H.ρ x^4)/720)) ∧
      (∃ C ≥ 0, ∀ᶠ n in atTop,
        0 ≤ p.cost (P n) (p.fit H.T)-reduced p (P n) ∧
        p.cost (P n) (p.fit H.T)-reduced p (P n) ≤ C/(L n:ℝ)^6)) := by
  constructor
  · intro n hn
    obtain ⟨M,hg⟩ := H.mesh_exists hn
    exact ⟨M,hg,H.pinned_unique he M⟩
  intro L M P hl hg hp
  refine ⟨fun n => ⟨H.pin_adm (hp n),fitted_admissible p.source_moment.1 (H.pin_adm (hp n))⟩,
    pin_uniform he hl hg hp,?_,pin_saving he hl hg hp⟩
  rw [← integral_div]
  exact pin_refit_limit he hl hg hp
end Branch


end Wits.Gaussian.Spline
