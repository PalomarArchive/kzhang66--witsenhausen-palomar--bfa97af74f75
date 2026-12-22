/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Dalgebra
public import Wits.V13KnotB1

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

theorem scaled_response (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hn : 0 < m) :
    ∃ S C, Monotone S ∧ affineAway S C ∧ C.card < m ∧ Signal p S ∧
      (m:ℝ)^4*(p.cost S (p.fit A) - p.cost B (p.fit A)) ≤ explicitCost p q := by
  obtain ⟨hl,hs⟩ := ceiling_cost p ((Real.sqrt_nonneg _).trans hm)
  rcases le_or_gt (gate p q) (cutoff m^2) with hg|hg
  · obtain ⟨S,C,h1,h2,h3,h4,h5⟩ := large_budget h hm hg
    exact ⟨S,C,h1,h2,h3,h4,h5.trans hl⟩
  exact ⟨fun _ => 0,∅,monotone_const,fun _ _ _ _ => ⟨0,0,fun _ _ => by simp⟩,
    by simpa using hn,V13.Knots.const_ok p 0,(zero_budget h hm hg).trans hs⟩

theorem lemma_D1 (p : Parameters) (q : ℝ) {A : ℝ → ℝ} (ha : Signal p A)
    (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q) (m : ℕ) (hn : 1 ≤ m) :
    ∃ S C, Monotone S ∧ affineAway S C ∧ C.card < m ∧ Admissible p.source S (p.fit A) ∧
      0 ≤ p.cost S (p.fit A) - V13.Knots.L p A ∧
      p.cost S (p.fit A) - V13.Knots.L p A ≤ explicitCost p q / (m:ℝ)^4 := by
  obtain ⟨B,h⟩ := response_exists ha
  obtain ⟨S,C,hs,hc,hb,hi,hp⟩ := scaled_response h hm hn
  rw [lower_eq h]
  have hn' : 0 < (m:ℝ) := Nat.cast_pos.mpr hn
  exact ⟨S,C,hs,hc,hb,fitted_cross hi ha,gap_min h hi,
    (le_div_iff₀ (pow_pos hn' 4)).mpr (by rwa [mul_comm])⟩

end Wits.Gaussian.V14
