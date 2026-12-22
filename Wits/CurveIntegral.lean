/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveLine

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Mesh
variable (M : Mesh a b n)

theorem cell_ii (hi : i < n) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume (M.edge i) (M.edge (i+1)) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (M.inc _ hi).le]
  exact hf.mono (M.subset hi)

theorem total_int (hf : ContinuousOn f (Icc a b)) :
    (∫ x in Icc a b, f x) =
      ∑ i ∈ Finset.range n, ∫ x in M.edge i..M.edge (i+1), f x := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le M.ab.le,
    intervalIntegral.sum_integral_adjacent_intervals (a := M.edge) (n := n) (fun k hk => M.cell_ii (i := k) hk hf),M.left,M.right]

theorem unit_int (hi : i < n) (f : ℝ → ℝ) :
    (∫ x in M.edge i..M.edge (i+1), f x) =
    M.width i*(∫ z in (-(1:ℝ)/2)..(1/2), f (M.atZ i z)) := by
  let d := M.edge i + M.width i/2
  have h : M.atZ i = fun z => d + M.width i*z := by
    ext z
    unfold atZ d;ring
  rw [h,intervalIntegral.integral_comp_add_mul f (M.positive hi).ne',
    smul_eq_mul,mul_inv_cancel_left₀ (M.positive hi).ne',
    show d+M.width i*(-1/2) = M.edge i by unfold d;ring,
    show d+M.width i*(1/2) = M.edge (i+1) by unfold d width;ring]

theorem widths :
    ∑ i ∈ Finset.range n, M.width i = b-a := by
  unfold width
  rw [Finset.sum_range_sub,M.left,M.right]

theorem offset (hi : i < n) (hx : x ∈ M.cell i) (hy : y ∈ M.cell i) :
    |x-y| ≤ M.width i := by
  have := M.positive hi
  unfold width
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem left_covered (hi : i ≤ n) : ∃ j < n, M.edge i ∈ M.cell j ∧ (i = j ∨ i = j+1) := by
  rcases hi.eq_or_lt with rfl|ht
  · have h : i-1 < i := by have := M.hn;omega
    refine ⟨i-1,h,?_,.inr (Nat.sub_add_cancel M.hn).symm⟩
    rw [cell,Nat.sub_add_cancel M.hn]
    exact right_mem_Icc.mpr (M.ordered (by omega) le_rfl)
  exact ⟨i,ht,left_mem_Icc.mpr (M.inc _ ht).le,.inl rfl⟩
end Mesh

end Wits.Gaussian.Spline
