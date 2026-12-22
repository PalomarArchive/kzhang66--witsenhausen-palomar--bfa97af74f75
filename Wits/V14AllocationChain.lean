/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14AllocationPiece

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

theorem chain_allocation {l : ℝ} (h : Response p A B)
    (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    {hf : (discontinuities B r).Finite}
    (hl : l < t) (hi : Icc l t ⊆ Icc (-r) r) :
    ∃ W : ℝ, 0 < W ∧ W ≤ bandCum p q (leftLim B t) - bandCum p q (rightLim B l) ∧
      Allocation p A B l t W ((inside (stateCuts p q r B hf) l t).card+1) := by
  by_cases hh : (inside (stateCuts p q r B hf) l t).Nonempty
  · obtain ⟨c,⟨hlc,hct⟩,he,hn⟩ := first_cut hh
    have hi' := (Icc_subset_Icc le_rfl hct.le).trans hi
    have hz := span_mass h hm hlc hi' he
    have hu := unit_allocation h hm hlc hi' he
    obtain ⟨w,hw,hb,ha⟩ := chain_allocation (hf := hf) h hm hct
      ((Icc_subset_Icc hlc.le le_rfl).trans hi)
    have hmono := cum_mono p q (h.strict.monotone.leftLim_le_rightLim (le_refl c))
    exact ⟨_,add_pos hz hw,by linarith only [hmono,hb],
      allocation_join h hlc hct (by omega) hu ha⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hh
    rw [he,Finset.card_empty]
    exact ⟨_,span_mass h hm hl hi he,le_rfl,unit_allocation h hm hl hi he⟩
termination_by (inside (stateCuts p q r B hf) l t).card
decreasing_by exact hn

theorem allocate_exact {W : ℝ} {k : ℕ} (hw : 0 < W) (ht : W ≤ M) (hn : 0 < n)
    (ha : Allocation p A B l t W k) :
    ∃ S C, Panel l t (rightLim B l) (leftLim B t) S C ∧ C.card+1 ≤ n+k ∧
      (∫ x in Ioc l t, panelLoss p A B S x) ≤ M^5/(n:ℝ)^4 := by
  obtain ⟨S,C,hs,hc,hp⟩ := ha n W hn hw
  rw [mul_div_cancel_right₀ _ hw.ne'] at hc
  refine ⟨S,C,hs,by exact_mod_cast hc,hp.trans ?_⟩
  rw [div_pow,← mul_div_assoc,← pow_succ']
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hw.le ht _) (by positivity)

end Wits.Gaussian.V14
