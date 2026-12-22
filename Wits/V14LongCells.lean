/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CutTangent

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}

theorem sum_inside (C : Finset ℝ) (a b t : ℝ) :
    (inside C a t).card + (inside C t b).card ≤ (inside C a b).card ∨
    ¬ (a ≤ t ∧ t ≤ b) := by
  by_cases hu : a ≤ t ∧ t ≤ b
  · left
    have hd : Disjoint (inside C a t) (inside C t b) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      exact not_lt.mpr (Finset.mem_filter.mp h1).2.2.le (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hd]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1,h2,h3.trans_le hu.2⟩
    · obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1,hu.1.trans_lt h2,h3⟩
  · exact Or.inr hu

theorem wide_tangent (hs : shortBound p T S K ε δ) (hc : 0 ≤ cellRate p T K ε)
    (hf : affineAway S C) (hi : Integrable (lost p S)) (hw : 0 ≤ w)
    (hab : a < b) (hk : Icc a b ⊆ K) (hδ : 0 < δ)
    (N : ℕ) (hl : b-a ≤ N * δ) :
    cellRate p T K ε * tangent w (b-a) (((inside C a b).card:ℝ)+N) ≤
      ∫ x in Ioc a b, lost p S x := by
  induction N generalizing a with
  | zero => simp at hl; linarith
  | succ n ih =>
    by_cases ht : b-a ≤ δ
    · refine le_trans ?_ (cut_tangent hs hc hf hi hw hab hk ht)
      refine mul_le_mul_of_nonneg_left ?_ hc
      unfold tangent
      push_cast
      linarith only [mul_nonneg (pow_nonneg hw 5) (Nat.cast_nonneg (α := ℝ) n)]
    let t := a+δ
    have hat : a < t := by unfold t;linarith
    have htb : t < b := by unfold t;linarith
    have hu := (sum_inside C a b t).resolve_right (not_not.mpr ⟨hat.le,htb.le⟩)
    have hm : ((inside C a t).card:ℝ) + (inside C t b).card ≤ (inside C a b).card :=
      by exact_mod_cast hu
    have h1 := cut_tangent hs hc hf hi hw hat
      (Subset.trans (Icc_subset_Icc le_rfl htb.le) hk) (by unfold t; linarith)
    have h2 := ih htb (Subset.trans (Icc_subset_Icc hat.le le_rfl) hk)
      (by push_cast at hl; unfold t;linarith)
    rw [← Ioc_union_Ioc_eq_Ioc hat.le htb.le,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn]
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    unfold tangent
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg hw 5)]

end Wits.Gaussian.V14
