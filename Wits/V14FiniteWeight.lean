/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14FixedLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design V13.Design.Mesh
open V13.Inverse V13.Refit V13.Knots V11
variable {p : Parameters} {T S V H : ℝ → ℝ} {K I : Set ℝ}
variable {a b t w ε δ α x z q r l c d : ℝ} {C : Finset ℝ}
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {m n : ℕ}
open scoped Classical

theorem canonical_design (ht : T ∈ p.canonical) :
    ∃ U : ℕ → ℝ → ℝ, ∃ D : ℕ → Finset ℝ, (∀ n, Signal p (U n)) ∧
      (∀ n, Admissible p.source (U n) (p.fit T)) ∧
      (∀ᶠ n in atTop, affineAway (U n) (D n) ∧ (D n).card ≤ n) ∧
      ∀ᶠ n : ℕ in atTop, (n:ℝ)^4*(p.cost (U n) (p.fit T) - p.optimum) ≤ explicitCost p (2*p.σ) := by
  have h := V13.Tail.self_best ht
  choose U D h1 h2 h3 h4 h5 using fun n : ℕ =>
    scaled_response (m := max n 1) h (signal_size ht)
      (show 0 < max n 1 from lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  refine ⟨U,D,h4,fun n => fitted_cross (h4 n) h.input,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ⟨h2 n,(h3 n).le.trans_eq (max_eq_left hn)⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [max_eq_left hn,ht.2.1] using h5 n

theorem finite_weight (ht : T ∈ p.canonical) :
    Integrable (Mesh.weight p T) ∧ coeff p T ≤ explicitCost p (2*p.σ) := by
  obtain ⟨U,D,hs,ha,hd,hb⟩ := canonical_design ht
  obtain ⟨k,V,hk,hv,hu,hi,hl⟩ := adapting_lower ha hd hb
  have he := (fourth_excess_limit ha hb).comp hk.tendsto_atTop
  have heq := fixed_limit (U := U ∘ k) ht hv (fun n => hs _) he hu
  subst V
  refine ⟨hi,le_of_not_gt fun hh => ?_⟩
  obtain ⟨n,hn,h'⟩ := ((hl _ hh).and (hk.tendsto_atTop.eventually hb)).exists
  exact not_le.mpr hn h'

end Wits.Gaussian.V14
