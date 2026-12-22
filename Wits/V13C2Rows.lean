/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Right

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem rhs_row (H : Probe D) :
    ∃ C > 0, ∀ {n} {M : Mesh a b n}, D.graded M → ∀ j ≤ n,
      |∫ y in Icc a b, H.rhs M (M.edge j) y| ≤ C/(n:ℝ)^3 := by
  obtain ⟨C,hC,hc⟩ := H.rhs_cell
  refine ⟨2*C,by positivity,?_⟩
  intro n M hg j hj
  let S := (Finset.range n).filter (fun i => i ∈ ({j-1,j} : Finset ℕ))
  have card : S.card ≤ 2 := by
    have hs : S ⊆ ({j-1,j} : Finset ℕ) := fun i hi => (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hs).trans (Finset.card_le_two)
  rw [M.total_int (H.rhs_cont M _)]
  let f (i : ℕ) := ∫ y in M.edge i..M.edge (i+1), H.rhs M (M.edge j) y
  have he : ∑ i ∈ S, f i = ∑ i ∈ Finset.range n, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hi' := Finset.mem_range.mp hi
    apply H.rhs_away M hi'
    intro h
    apply hni
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases h with h|h
    · exact .inr (congrArg Fin.val (edge_inj M (i := ⟨i,by omega⟩) (j := ⟨j,by omega⟩) h))
    · have h' : i+1 = j := congrArg Fin.val (edge_inj M (i := ⟨i+1,by omega⟩) (j := ⟨j,by omega⟩) h)
      exact .inl (by omega)
  change |∑ i ∈ Finset.range n, f i| ≤ _
  rw [← he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => C/(n:ℝ)^3)
    (fun i hi => hc hg i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (M.edge j))).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
end Probe
end Wits.Gaussian.Spline.Off
