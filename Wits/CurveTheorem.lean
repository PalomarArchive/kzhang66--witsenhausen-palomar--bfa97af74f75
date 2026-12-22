/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveKnots

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem linear_exact {M : Mesh a b n} (hp : H.projects M P) {d e : ℝ}
    (hl : ∀ x ∈ Icc a b, H.T x = d*x+e) : P = H.T := by
  have ha : M.affine H.T := by
    intro i hi t ht
    rw [hl _ (M.subset hi (M.blend_mem hi ht)),hl _ (M.node hi.le),hl _ (M.node hi)]
    unfold blend;ring
  apply (H.projection_unique M).unique hp
  refine ⟨fun _ _ => rfl,ha,?_⟩
  intro f _
  simp only [normErr,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,integral_zero]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact mul_nonneg (H.wp hx).le (sq_nonneg _)

theorem scheme (H : Branch p a b) (L : ℕ → ℕ) (hn : ∀ n, 0 < L n) :
    ∃ (M : ∀ n, Mesh a b (L n)) (P : ℕ → ℝ → ℝ), ∀ n,
      H.graded (M n) ∧ H.projects (M n) (P n) := by
  choose M hg using fun n => H.mesh_exists (hn n)
  choose P hp using fun n => (H.projection_unique (M n)).exists
  exact ⟨M,P,fun n => ⟨hg n,hp n⟩⟩

/- Proposition 5.4. Here L can be any sequence of positive cell counts
   diverging to infinity. Take L n = n+1 for the entire sequence.
   The hypotheses on the derivatives of the branch are one-sided at the
   two endpoints. All costs refer to the actual Gaussian product channel. -/
theorem proposition_5_4 (H : Branch p a b) :
    (∀ n : ℕ, 0 < n → ∃ M : Mesh a b n, H.graded M ∧ ∃! P, H.projects M P) ∧
    (∀ (L : ℕ → ℕ) (M : ∀ n, Mesh a b (L n)) (P : ℕ → ℝ → ℝ),
      Tendsto L atTop atTop → (∀ n, H.graded (M n)) → (∀ n, H.projects (M n) (P n)) →
      (∀ n, Admissible p.source (P n) (p.fit H.T) ∧ Admissible p.source (P n) (p.fit (P n))) ∧
      (∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |P n x-H.T x| ≤ C/(L n:ℝ)^2) ∧
      Tendsto (fun n => (L n:ℝ)^4*(reduced p (P n) - reduced p H.T)) atTop
        (𝓝 ((∫ x in Icc a b, H.w x*H.q x^2/H.ρ x^4)/720)) ∧
      (∃ C ≥ 0, ∀ᶠ n in atTop,
        0 ≤ p.cost (P n) (p.fit H.T)-reduced p (P n) ∧
        p.cost (P n) (p.fit H.T)-reduced p (P n) ≤ C/(L n:ℝ)^8)) := by
  constructor
  · intro n hn
    obtain ⟨M,hg⟩ := H.mesh_exists hn
    exact ⟨M,hg,H.projection_unique M⟩
  intro L M P hl hg hp
  refine ⟨fun n => ⟨H.proj_adm (hp n),fitted_admissible p.source_moment.1 (H.proj_adm (hp n))⟩,
    uniform_error hl hg hp,?_,eighth_order hl hg hp⟩
  rw [← integral_div]
  exact refit_limit hl hg hp
end Branch

end Wits.Gaussian.Spline
