/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndCoarse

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

variable {H : ℕ}

noncomputable def stepCost (p : Parameters) (A B : ℝ → ℝ) (H : ℕ) (δ M : ℝ) (x : ℝ) :=
  Knots.bill p A x (B x)+lossBound p M δ H

theorem step_int (h : Response p A B) (H : ℕ) (δ M : ℝ) :
    Integrable (stepCost p A B H δ M) p.source :=
  (row_int (fitted_cross h.output h.input) _).add (integrable_const _)

theorem flat_grid (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M)
    (hd : 0 ≤ δ) (hx : x = -(H:ℝ)+(s:ℝ)*δ) (hr : x ≤ H) :
    ∃ z, Piecewise p A H s x z ∧
      z ≤ ∫ t in Ioc (-(H:ℝ)) x, stepCost p A B H δ M t ∂p.source := by
  induction s generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hx
    subst x
    exact ⟨0,.start,by simp⟩
  | succ s ih =>
    let y := -(H:ℝ)+(s:ℝ)*δ
    have he : x = y+δ := by unfold y;push_cast at hx;linarith
    have h₀ : -(H:ℝ) ≤ y := le_add_of_nonneg_right (by positivity)
    have h₁ : y ≤ x := by linarith only [he,hd]
    obtain ⟨u,hu,hg⟩ := ih rfl (h₁.trans hr)
    have hy := abs_le.mpr ⟨h₀,h₁.trans hr⟩
    have ht := abs_le.mpr ⟨h₀.trans h₁,hr⟩
    refine ⟨_,.add (B y) (B y) hu hy ht h₁,?_⟩
    have hi := step_int h H δ M
    rw [←Ioc_union_Ioc_eq_Ioc h₀ h₁,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hi.integrableOn hi.integrableOn]
    exact add_le_add hg (flat_price h hm hy ht h₁ (show x-y ≤ δ by linarith only [he]))

theorem flat_global (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M)
    (hd : 0 ≤ δ) (he : (s:ℝ)*δ=2*H) :
    ∃ z, Piecewise p A H s (H:ℝ) z ∧ z ≤ Knots.L p A + lossBound p M δ H := by
  obtain ⟨z,hh,hz⟩ := flat_grid h hm hd (show (H:ℝ) = -(H:ℝ)+s*δ by linarith) le_rfl
  have hv := Knots.cap_pos p ((Real.sqrt_nonneg _).trans hm)
  have hb : 0 ≤ lossBound p M δ H := by unfold lossBound;positivity
  have hj : Integrable (fun x => Knots.bill p A x (B x)) p.source := row_int (fitted_cross h.output h.input) _
  have hk : 0 ≤ᵐ[p.source] stepCost p A B H δ M := .of_forall fun _ =>
    add_nonneg (add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _)) hb
  refine ⟨z,hh,hz.trans ((setIntegral_le_integral (step_int h H δ M) hk).trans_eq ?_)⟩
  unfold stepCost
  rw [integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul,
    lower_eq h,cost,J_row (fitted_cross h.output h.input)]
  rfl

end Wits.Gaussian.V13.Design.Mesh
