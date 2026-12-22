/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem proposition_E28 (H : Branch p a b) :
    (∀ n : ℕ, 0 < n → ∃ N : Mesh a b n, H.graded N ∧ ∃! P, H.projects N P) ∧
    (∀ x ∈ Icc a b,
      HasDerivAt (row (p.k^2) (R (p.fit H.T)) x) (H.slope x) (H.T x) ∧
      H.lin x = dens p x*H.slope x/H.w x ∧
      HasDerivWithinAt H.lin (H.linD x) (Icc a b) x ∧
      HasDerivWithinAt H.linD (H.linDD x) (Icc a b) x) ∧
    (∀ (L : ℕ → ℕ) (M : ∀ n, Mesh a b (L n)) (P : ℕ → ℝ → ℝ),
      Tendsto L atTop atTop → (∀ n, H.graded (M n)) → (∀ n, H.projects (M n) (P n)) →
      (∀ n, Admissible p.source (P n) (p.fit H.T) ∧ Admissible p.source (P n) (p.fit (P n))) ∧
      (∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |P n x-H.T x| ≤ C/(L n:ℝ)^2) ∧
      Tendsto (fun n => 720*(L n:ℝ)^4*(reduced p (P n) - reduced p H.T)) atTop
        (𝓝 (∫ x in Icc a b, (1/2*dens p x*(2*p.k^2+
          deriv (deriv (R (p.fit H.T))) (H.T x))*H.q x^2 - H.w x*H.q x*H.linDD x)/H.ρ x^4)) ∧
      (∃ C ≥ 0, ∀ᶠ n in atTop,
        0 ≤ p.cost (P n) (p.fit H.T)-reduced p (P n) ∧
        p.cost (P n) (p.fit H.T)-reduced p (P n) ≤ C/(L n:ℝ)^8)) := by
  refine ⟨fun n hn => ?_,fun x hx => ⟨H.slope_row x,H.lin_def hx,H.lin_smooth.first x hx,
    H.lin_smooth.second x hx⟩,?_⟩
  · obtain ⟨N,hg⟩ := H.mesh_exists hn
    exact ⟨N,hg,H.projection_unique N⟩
  intro L M P hl hg hp
  refine ⟨fun n => ⟨H.proj_adm (hp n),fitted_admissible p.source_moment.1 (H.proj_adm (hp n))⟩,
    uniform_error hl hg hp,?_,eighth_order hl hg hp⟩
  have he (x) : (1/2*dens p x*(2*p.k^2+
          deriv (deriv (R (p.fit H.T))) (H.T x))*H.q x^2 - H.w x*H.q x*H.linDD x)/H.ρ x^4 =
          720*H.offCoeff x := by unfold offCoeff quad risk2;ring
  simp_rw [he]
  rw [integral_const_mul]
  simp_rw [mul_assoc (720:ℝ)]
  exact (refit_limit hl hg hp).const_mul _
end Branch
end Wits.Gaussian.Spline.Off
