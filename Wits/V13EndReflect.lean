/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndConvergence
public import Wits.RemoteReflect
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

open Remote

noncomputable def weight (p : Parameters) (A : ℝ → ℝ) (x : ℝ) :=
  (p.k^2*dens p x * (deriv (deriv A) x)^2 / deriv A x)^((1:ℝ)/5)

noncomputable def massW (p : Parameters) (A : ℝ → ℝ) :=
  ∫ x, weight p A x

theorem mirror_deriv (A : ℝ → ℝ) : deriv (flipLaw A) = fun x => deriv A (-x) := by
  funext x
  unfold flipLaw
  rw [deriv.fun_neg,deriv_comp_neg,neg_neg]

theorem mirror_weight (p : Parameters) (A : ℝ → ℝ) (x : ℝ) :
    weight p (flipLaw A) x = weight p A (-x) := by
  have hf : dens p x = dens p (-x) :=
    le_antisymm (Stage.dens_down p (by simp)) (Stage.dens_down p (by simp))
  unfold weight
  rw [mirror_deriv,deriv_comp_neg,neg_sq,hf]

theorem mirror_mass (p : Parameters) (A : ℝ → ℝ) :
    massW p (flipLaw A) = massW p A := by
  unfold massW
  simp_rw [mirror_weight]
  exact integral_neg_eq_self _ volume

theorem exceptional_null (p : Parameters) (A : ℝ → ℝ) {S : Set ℝ} (hs : S.Countable) :
    (∫ x in Sᶜ, weight p A x) = massW p A := by
  unfold massW
  symm
  rw [←setIntegral_univ]
  symm
  exact setIntegral_congr_set (by
    filter_upwards [show ∀ᵐ x : ℝ, x ∉ S from hs.ae_notMem volume] with x hx
    exact (iff_of_true hx (mem_univ x)))

theorem reflection_minimum {S : Set (ℝ → ℝ)} (p : Parameters) (ha : A ∈ S)
    (h : ∀ T ∈ S, T = A ∨ T = flipLaw A) :
    IsLeast (massW p '' S) (massW p A) := by
  refine ⟨mem_image_of_mem _ ha,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  rcases h f hf with rfl | rfl
  · exact le_rfl
  exact (mirror_mass p _).symm.le

end Wits.Gaussian.V13.Design.Mesh
