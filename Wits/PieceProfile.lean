/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointLimit
public import Wits.PieceShares

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
namespace Family
open Branch
variable {ι : Type} [Fintype ι] [Nonempty ι] {p : Parameters} {T : ℝ → ℝ} (G : Family ι p T)

def base (i : ι) (x : ℝ) := ((G.H i).w x*(G.H i).q x^2) ^ (1/5:ℝ)
def mass (i : ι) := ∫ x in G.D i, G.base i x

omit [Nonempty ι] [Fintype ι] in
theorem profile (i : ι) :
    0 ≤ G.mass i ∧ G.mass i ^ 5/720 ≤ G.leading i ∧
    sInf (scores (G.D i) (G.base i)) = G.mass i^5/720 := by
  let H := G.H i
  have hc : ContinuousOn (G.base i) (G.D i) :=
    (H.wc.mul (H.qc.pow 2)).rpow_const (fun x _ => Or.inr (by norm_num))
  have hn : ∀ x ∈ G.D i, 0 ≤ G.base i x :=
    fun x hx => Real.rpow_nonneg (mul_nonneg (H.wp hx).le (sq_nonneg _)) _
  have hd : 0 < volume.real (G.D i) := by
    rw [D,Real.volume_real_Icc_of_le H.ab.le]
    exact sub_pos.mpr H.ab
  refine ⟨setIntegral_nonneg measurableSet_Icc hn,?_,fifth_root_infimum isCompact_Icc hd hc hn⟩
  apply (coefficient_lower isCompact_Icc hc hn H.dens_cont H.dens_pos H.prob).trans_eq
  unfold Spline.coeff leading
  rw [← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only [base,Branch.coeff,H]
  rw [fifth_root_of_profile (mul_nonneg ((G.H i).wp hx).le (sq_nonneg _))]

omit [Nonempty ι] in
theorem total_min (hs : ∑ i, G.s i = 1) :
    (∑ i, G.mass i)^5/720 ≤ Allocation.score G.mass G.s ∧ Allocation.score G.mass G.s ≤ G.total ∧
    (0 < ∑ i, G.mass i → (Allocation.score G.mass G.s = (∑ i, G.mass i)^5/720 ↔
       ∀ i, G.s i = G.mass i / ∑ j, G.mass j)) := by
  have h := fun i => (G.profile i).1
  refine ⟨Allocation.share_lower h G.pos hs,?_,fun hr => Allocation.share_eq h hr G.pos hs⟩
  rw [Allocation.score,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (G.profile i).2.1 (by positivity)
end Family
end Wits.Gaussian.Spline
