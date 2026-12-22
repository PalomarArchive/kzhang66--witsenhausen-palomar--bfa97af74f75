/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14EqualPanels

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

def Allocation (p : Parameters) (A B : ℝ → ℝ) (l t z : ℝ) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (W : ℝ), 0 < n → 0 < W →
    ∃ S C, Panel l t (rightLim B l) (leftLim B t) S C ∧
      (C.card:ℝ)+1 ≤ (n:ℝ)*z/W+(k:ℝ) ∧
      (∫ x in Ioc l t, panelLoss p A B S x) ≤ z*(W/(n:ℝ))^4

theorem unit_allocation (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    {hf : (discontinuities B r).Finite}
    (hl : l < t) (hi : Icc l t ⊆ Icc (-r) r)
    (he : inside (stateCuts p q r B hf) l t = ∅) :
    Allocation p A B l t (bandCum p q (leftLim B t)-bandCum p q (rightLim B l)) 1 := by
  intro n W hn hw
  have hz := span_mass h hm hl hi he
  obtain ⟨hc,j,hj⟩ := whole_unit h hm hl hi he
  have heq := cum_unit p q (hj (left_mem_Icc.mpr hc.ab.le)).1 hc.ab.le
    (hj (right_mem_Icc.mpr hc.ab.le)).2
  rw [heq] at hz ⊢
  obtain ⟨hd,hb⟩ := divide_power hn hw hz
  obtain ⟨S,C,hs,hc',hp⟩ := equal_panels hm hc hj hd
  rw [(right_inverse h l).1,(left_inverse h t).1] at hs hp
  refine ⟨S,C,hs,?_,hp.trans hb⟩
  rw [Nat.cast_one]
  refine le_trans (show (C.card:ℝ)+1 ≤ (number n W
    (bandWeight p q j * (leftLim B t - rightLim B l)):ℝ) by exact_mod_cast hc') ?_
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem allocation_join {u v : ℝ} {i j k : ℕ} (h : Response p A B)
    (hl : l < c) (hr : c < t) (hk : i+j ≤ k)
    (hs : Allocation p A B l c u i) (ht : Allocation p A B c t v j) :
    Allocation p A B l t (u+v) k := by
  intro n W hn hw
  obtain ⟨S,C,hS,hC,h1⟩ := hs n W hn hw
  obtain ⟨T,D,hT,hD,h2⟩ := ht n W hn hw
  have hm := h.strict.monotone.leftLim_le_rightLim (le_refl c)
  refine ⟨_,_,hS.join hT hl hr hm,?_,?_⟩
  · have hc : ((newCuts c C D).card:ℝ)+1 ≤ ((C.card:ℝ)+1)+((D.card:ℝ)+1) := by
      exact_mod_cast new_count c C D
    have hk' : (i:ℝ)+(j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    rw [mul_add,add_div]
    linarith
  · rw [splice_integral h hS hT hl hr hm,add_mul]
    exact add_le_add h1 h2

end Wits.Gaussian.V14
