/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PanelCost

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

theorem line_price (hc : Cell p A B a b) (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hj : Icc a b ⊆ Icc (j:ℝ) ((j:ℝ)+1)) :
    (∫ x in Ioc (coord p A a) (coord p A b),
      panelLoss p A B (linePanel (coord p A a) (coord p A b) a b) x) ≤
    (bandWeight p q j*(b-a))^5 := by
  rw [mul_pow,(band_eq p q j).2,← integral_Icc_eq_integral_Ioc]
  refine le_trans (le_of_eq ?_) (hc.unit_price hm hj)
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  rw [panelLoss,rowGap,line_on hx]
  rfl

theorem cell_split (hc : Cell p A B a b) (ha : a < d) (hb : d < b) :
    Cell p A B a d ∧ Cell p A B d b :=
  ⟨occupied hc.h ha ((Icc_subset_Icc le_rfl hb.le).trans hc.occ),
    occupied hc.h hb ((Icc_subset_Icc ha.le le_rfl).trans hc.occ)⟩

theorem equal_length {n : ℕ} (ha : a < b) (hn : 0 < n) :
    ∃ d ∈ Ioo a b, d-a = (b-a)/((n:ℝ)+1) ∧
      (b-d)/(n:ℝ) = (b-a)/((n:ℝ)+1) := by
  have hp := sub_pos.mpr ha
  have hq : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 < (b-a)/((n:ℝ)+1) := by positivity
  have ht : (b-a)/((n:ℝ)+1) < b-a := div_lt_self hp (by linarith)
  refine ⟨a+(b-a)/((n:ℝ)+1),⟨by linarith,by linarith⟩,by ring,?_⟩
  field_simp
  ring

end Wits.Gaussian.V14
