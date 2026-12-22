/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotPartition

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

variable {ι : Type} [Fintype ι]
def total (G : Partition p ι) (r : ℝ) := ∑ i, price p (G.cell i) (G.center i) r
def L (p : Parameters) (A : ℝ → ℝ) := ∫ x, sInf (range (bill p A x)) ∂p.source

theorem lower_eq (h : Response p A B) : L p A = p.cost B (p.fit A) := by
  have hb := fitted_cross h.output h.input
  rw [L,cost,J_row hb]
  apply integral_congr_ae
  filter_upwards with x
  apply IsLeast.csInf_eq
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨w,rfl⟩
  exact h.opt x w

theorem total_price (G : Partition p ι) (hd : ∀ i, (aux p).source.real (G.cell i) ≤ ρ) (r : ℝ) :
    0 ≤ total G r ∧ total G r ≤ basic p*decay p r*ρ^2/2 := by
  obtain ⟨i,hi,hh⟩ := G.disjoint r
  have hz (j : ι) (_ : j ∈ Finset.univ) (hne : j ≠ i) :
      price p (G.cell j) (G.center j) r = 0 :=
    off_cell (G.meas j) (G.interval j) (G.centroid j) (fun hj => hne (hh j hj))
  rw [total,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) hz]
  exact ⟨price_nn (G.centroid i) r,cell_bound (G.meas i) (G.interval i) (G.centroid i) (hd i) r⟩

theorem loss_identity (G : Partition p ι) (h : Response p A B) :
    Integrable (total G) (db p B) ∧
    table G A - L p A = 2*p.k^2*(∫ r, total G r ∂db p B) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) := (price_fubini h (G.centroid i)).1
  have hb := fitted_cross h.output h.input
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [table,lower_eq h,cost,J_row hb,G.sum_integrals (row_int hb _),←Finset.sum_sub_distrib]
  unfold total
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(best_constant h (G.centroid i)).1]
  exact cell_exact h (G.centroid i)

theorem bound_B1 (G : Partition p ι) (ha : Signal p A)
    (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M) (hd : ∀ i, (aux p).source.real (G.cell i) ≤ ρ) :
    table G A - budget p M * ρ^2 ≤ L p A ∧ L p A ≤ table G A := by
  obtain ⟨B,h⟩ := response_exists ha
  obtain ⟨hi,he⟩ := loss_identity G h
  obtain ⟨hj,hw⟩ := total_weight h hm
  have hn := basic_pos p
  have hy := p.Kpos
  have hu : (∫ r, total G r ∂db p B) ≤
      ∫ r, (basic p*ρ^2/2)*decay p r ∂db p B := by
    apply integral_mono hi (hj.const_mul _)
    intro r
    exact (total_price G hd r).2.trans_eq (by ring)
  rw [integral_const_mul] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*p.k^2 by positivity)
  have hk : 0 ≤ (∫ r, total G r ∂db p B) :=
    integral_nonneg fun r => (total_price G hd r).1
  rw [sub_le_comm,he,budget]
  exact ⟨hf.trans_eq (by ring),sub_nonneg.mp (he.symm ▸
    (show 0 ≤ 2*p.k^2*(∫ r, total G r ∂db p B) by positivity))⟩
end Knots

end Wits.Gaussian.V13
