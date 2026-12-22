/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14LineBound
public import Wits.V13InverseSmall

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

theorem equal_panels (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hc : Cell p A B a b) (hj : Icc a b ⊆ Icc (j:ℝ) ((j:ℝ)+1))
    (hn : 0 < n) :
    ∃ S C, Panel (coord p A a) (coord p A b) a b S C ∧ C.card + 1 ≤ n ∧
      (∫ x in Ioc (coord p A a) (coord p A b), panelLoss p A B S x) ≤
        (n:ℝ)*(bandWeight p q j*(b-a)/(n:ℝ))^5 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨_,_,line_ok hc.inc hc.ab,by simp,by simpa using line_price hc hm hj⟩
    have hn' := Nat.pos_of_ne_zero hz
    obtain ⟨d,⟨ha,hb⟩,h1,h2⟩ := equal_length hc.ab hn'
    obtain ⟨hc₁,hc₂⟩ := cell_split hc ha hb
    have hL := line_ok hc₁.inc hc₁.ab
    have hq := line_price hc₁ hm ((Icc_subset_Icc le_rfl hb.le).trans hj)
    obtain ⟨T,D,hT,hD,hw⟩ := ih hc₂ ((Icc_subset_Icc ha.le le_rfl).trans hj) hn'
    refine ⟨_,_,hL.join hT hc₁.inc hc₂.inc le_rfl,?_,?_⟩
    · have hu := new_count (coord p A d) ∅ D
      rw [Finset.card_empty] at hu
      omega
    · rw [splice_integral hc.h hL hT hc₁.inc hc₂.inc le_rfl]
      refine (add_le_add hq hw).trans_eq ?_
      rw [Nat.cast_succ,h1,mul_div_assoc (bandWeight p q j) (b-d),h2,
        mul_div_assoc (bandWeight p q j) (b-a),add_mul,one_mul,add_comm]

end Wits.Gaussian.V14
