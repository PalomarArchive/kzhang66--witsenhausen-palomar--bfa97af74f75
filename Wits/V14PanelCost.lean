/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PanelJoin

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

theorem splice_integral (h : Response p A B)
    (hs : Panel l c a b S C) (ht : Panel c t d e T D)
    (hl : l < c) (hr : c < t) (hb : b ≤ d) :
    (∫ x in Ioc l t, panelLoss p A B (splice c S T) x) =
    (∫ x in Ioc l c, panelLoss p A B S x) +
    (∫ x in Ioc c t, panelLoss p A B T x) := by
  have hi := (gap_int h ((hs.join ht hl hr hb).signal p)).2.1
  rw [← Ioc_union_Ioc_eq_Ioc hl.le hr.le,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [panelLoss,rowGap,splice,if_pos hx.2]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [panelLoss,rowGap,splice,if_neg (not_le.mpr hx.1)]

def linePanel (l t a b x : ℝ) := secant l t a b (max l (min t x))

theorem line_on (hx : x ∈ Icc l t) :
    linePanel l t a b x = secant l t a b x := by
  rw [linePanel,min_eq_right hx.2,max_eq_right hx.1]

theorem line_ok (hl : l < t) (ha : a < b) :
    Panel l t a b (linePanel l t a b) ∅ := by
  refine ⟨fun _ _ hx => (strict_secant hl ha).monotone
    (max_le_max le_rfl (min_le_min le_rfl hx)),?_,?_,?_⟩
  · intro x hx
    simp [linePanel,max_eq_left ((min_le_right t x).trans hx),secant]
  · intro x hx
    rw [linePanel,min_eq_left hx,max_eq_right hl.le,secant]
    have hp := sub_pos.mpr hl
    field_simp
    ring
  · intro i j hi _ hj _
    refine ⟨a-l*(b-a)/(t-l),(b-a)/(t-l),fun x hx => ?_⟩
    rw [line_on ⟨hi.trans hx.1.le,hx.2.le.trans hj⟩,secant]
    ring

end Wits.Gaussian.V14
