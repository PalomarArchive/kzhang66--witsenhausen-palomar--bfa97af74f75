/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14InnerBudget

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

theorem panel_mass (h : Response p A B) (hs : Signal p S) {E : Set ℝ}
    (he : MeasurableSet E) :
    (∫ x in E, panelLoss p A B S x) = ∫ x in E, rowGap p A B S x ∂p.source := by
  rw [← integral_indicator he,← integral_indicator he]
  have hh := (Gain.to_density ((gap_int h hs).1.indicator he)).2
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ E <;> simp [panelLoss,hx]

theorem gap_identity (h : Response p A B) (hs : Signal p S) :
    p.cost S (p.fit A) - p.cost B (p.fit A) = ∫ x, rowGap p A B S x ∂p.source :=
  (gap_int h hs).2.2.symm.trans (Gain.to_density (gap_int h hs).1).2

theorem gap_min (h : Response p A B) (hs : Signal p S) :
    0 ≤ p.cost S (p.fit A) - p.cost B (p.fit A) := by
  rw [gap_identity h hs]
  exact integral_nonneg fun x => sub_nonneg.mpr (h.opt x (S x))

theorem bill_nn (p : Parameters) (A : ℝ → ℝ) (x v : ℝ) : 0 ≤ bill p A x v :=
  add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)

theorem split_gap (h : Response p A B) (hs : Signal p S) (m : ℕ) :
    p.cost S (p.fit A) - p.cost B (p.fit A) =
      (∫ x in Ioc (-cutoff m) (cutoff m), panelLoss p A B S x) +
      (∫ x in tailset m, rowGap p A B S x ∂p.source) := by
  have ht : tailset m = (Icc (-cutoff m) (cutoff m))ᶜ := by
    ext x
    simp only [tailset,mem_setOf_eq,mem_compl_iff,mem_Icc,← abs_le,not_le]
  rw [gap_identity h hs,← integral_Icc_eq_integral_Ioc,panel_mass h hs measurableSet_Icc,
    ht,integral_add_compl measurableSet_Icc (gap_int h hs).1]

theorem panel_range (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hs : Panel (-r) r (rightLim B (-r)) (leftLim B r) S C) (x : ℝ) :
    |S x| ≤ 2*r+cap p q := by
  obtain ⟨h1,h2⟩ := hs.mem x
  have hb : |state p B (S x)| ≤ r := abs_le.mpr
    ⟨(right_inverse h (-r)).2.1.symm.le.trans (h.state_mono h1),
      (h.state_mono h2).trans_eq (left_inverse h r).2.1⟩
  exact (state_cap h hm _).trans (by linarith)

end Wits.Gaussian.V14
