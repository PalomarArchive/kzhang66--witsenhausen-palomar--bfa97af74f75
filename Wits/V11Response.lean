/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Proposal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {plan : p.Plan}
def upper (w : plan.Output) (n : ℕ) : ℝ := w.e.z n+7*η n/2

theorem best_response (ha : Signal p A) :
    ∃ B, (∀ x, Last (p.k^2) (R (p.fit A)) x (B x)) ∧
      Admissible p.source B (p.fit A) ∧ p.cost B (p.fit A) ≤ fittedCost p A := by
  obtain ⟨B,hb,hc,_⟩ := excess_formula p.Kpos p.source_moment.1 (fit_ok ha)
  refine ⟨B,hb,hc,?_⟩
  change Admissible p.source B (p.fit A) at hc
  unfold fittedCost cost
  rw [J_row hc,J_row (fit_ok ha)]
  exact integral_mono (row_int hc _) (row_int (fit_ok ha) _) fun x => (hb x).1 (A x)

theorem stage_upper (w : plan.Output) (n : ℕ) :
    p.cost (w.U n) (w.d n) ≤ upper w n ∧ upper w n-lower w n ≤ (1/2:ℝ)^(n+1) :=
  ((p.theorem_4_1_limits w.e w.obj w.along).1 n).2.2

theorem stage_curves (w : plan.Output) :
    ∃ B : ℕ → ℝ → ℝ, ∀ n, (∀ x, Last (p.k^2) (R (refitted w n)) x (B n x)) ∧
      Signal p (B n) ∧ p.optimum ≤ fittedCost p (B n) ∧
      fittedCost p (B n) ≤ p.cost (B n) (refitted w n) ∧
      p.cost (B n) (refitted w n) ≤ fittedCost p (w.U n) ∧
      fittedCost p (w.U n) ≤ upper w n ∧
      (∫ z, diffSq (B n) (refitted w n) (p.fit (B n)) z ∂p.source.prod noise) ≤
        upper w n-lower w n := by
  choose B h1 h2 h3 using fun n => best_response (signal_sq (w.along.adm n))
  refine ⟨B,fun n => ?_⟩
  have hl : p.optimum ≤ fittedCost p (B n) := cost_lower p.Kpos (fit_ok (signal_sq (h2 n)))
  have hu : fittedCost p (w.U n) ≤ upper w n :=
    (refit p.source_moment.1 (w.along.adm n) _).trans (stage_upper w n).1
  have eq : (∫ z, diffSq (B n) (refitted w n) (p.fit (B n)) z ∂p.source.prod noise) =
      p.cost (B n) (p.fit (w.U n))-fittedCost p (B n) := shared_projection p.source_moment.1 (h2 n) _
  exact ⟨h1 n,signal_sq (h2 n),hl,refit p.source_moment.1 (h2 n) _,h3 n,hu,
    eq.le.trans (sub_le_sub ((h3 n).trans hu) (((stage_lower w).1 n).trans hl))⟩

theorem theorem_3_8_curves (w : plan.Output) {r : Bits} (ht : Tendsto w.e.seq atTop (𝓝 r))
    (ho : p.cost (p.T r) (p.d r) = p.optimum) :
    ∃ B : ℕ → ℝ → ℝ, (∀ n x, Last (p.k^2) (R (refitted w n)) x (B n x)) ∧
      Tendsto (fun n => Gamma w n (B n)) atTop (𝓝 0) ∧
      Tendsto (fun n => p.mse (B n) (p.fit (B n)) (p.T r) (p.d r)) atTop (𝓝 0) := by
  obtain ⟨B,h⟩ := stage_curves w
  have hβ : Tendsto (fun n => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n => Gamma w n (B n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ
    · intro n
      obtain ⟨_,_,h₁,h₂,_⟩ := h n
      exact sub_nonneg.mpr ((((stage_lower w).1 n).trans h₁).trans h₂)
    · intro n
      obtain ⟨_,_,_,_,h₁,h₂,_⟩ := h n
      exact (sub_le_sub (h₁.trans h₂) (le_refl (lower w n))).trans (stage_upper w n).2
  exact ⟨B,fun n => (h n).1,he,(theorem_3_8_equivalence w ht ho B (fun n => (h n).2.1)).mpr he⟩

end Wits.Gaussian.V11
