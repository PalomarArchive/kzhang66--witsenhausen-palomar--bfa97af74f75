/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14OpenCell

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

theorem cut_tangent {a : ℝ} (hs : shortBound p T S K ε δ) (hc : 0 ≤ cellRate p T K ε)
    (hf : affineAway S C) (hi : Integrable (lost p S)) (hw : 0 ≤ w)
    (hab : a < b) (hk : Icc a b ⊆ K) (hl : b-a ≤ δ) :
    cellRate p T K ε * tangent w (b-a) (((inside C a b).card:ℝ)+1) ≤
      ∫ x in Ioc a b, lost p S x := by
  by_cases hh : (inside C a b).Nonempty
  · obtain ⟨t,⟨hat,htb⟩,he,hn⟩ := first_cut hh
    have hlu := open_cell hs hat (Subset.trans (Icc_subset_Icc le_rfl htb.le) hk)
      (by linarith) (hf a t hat he)
    have h1 : cellRate p T K ε * tangent w (t-a) 1 ≤ ∫ x in Ioc a t, lost p S x :=
      (mul_le_mul_of_nonneg_left (by simpa using tangent_le hw (sub_nonneg.mpr hat.le) (by norm_num : (0:ℝ)<1)) hc).trans hlu
    have h2 := cut_tangent hs hc hf hi hw htb
      (Subset.trans (Icc_subset_Icc hat.le le_rfl) hk) (by linarith)
    rw [← Ioc_union_Ioc_eq_Ioc hat.le htb.le,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn]
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have h3 : ((inside C t b).card:ℝ)+1 ≤ (inside C a b).card := by exact_mod_cast hn
    unfold tangent
    linarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg hw 5)]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hh
    apply le_trans _ (open_cell hs hab hk hl (hf a b hab he))
    refine mul_le_mul_of_nonneg_left ?_ hc
    simpa [he] using tangent_le hw (sub_nonneg.mpr hab.le) (by norm_num : (0:ℝ)<1)
termination_by (inside C a b).card
decreasing_by exact hn

theorem tangent_at_mean {d n : ℝ} (hn : 0 < n) :
    tangent (d/n) d n = d^5/n^4 := by
  unfold tangent
  field_simp
  ring

theorem local_sum (hs : shortBound p T S K ε δ) (hc : 0 ≤ cellRate p T K ε)
    (hf : affineAway S C) (hi : Integrable (lost p S))
    (hab : a < b) (hk : Icc a b ⊆ K) (hl : b-a ≤ δ) :
    cellRate p T K ε * (b-a)^5 / (((inside C a b).card:ℝ)+1)^4 ≤
      ∫ x in Ioc a b, lost p S x := by
  have hpos : 0 < ((inside C a b).card:ℝ)+1 := by positivity
  rw [mul_div_assoc,← tangent_at_mean hpos]
  exact cut_tangent hs hc hf hi (div_nonneg (sub_nonneg.mpr hab.le) hpos.le) hab hk hl

end Wits.Gaussian.V14
