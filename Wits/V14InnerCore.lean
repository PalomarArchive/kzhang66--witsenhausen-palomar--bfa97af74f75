/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14IntervalBoundary

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}
open scoped Classical
variable {J : Set ℝ} {c d q : ℝ}

def innerCore (I : Set ℝ) (n : ℕ) : Set ℝ :=
  Icc (-(n:ℝ)) (n:ℝ) ∩ ⋂ y ∈ (interior I)ᶜ, {x | 1/((n:ℝ)+1) ≤ dist x y}
theorem innerCore_compact (I : Set ℝ) (n : ℕ) : IsCompact (innerCore I n) :=
  isCompact_Icc.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const))
theorem innerCore_interior (I : Set ℝ) (n : ℕ) : innerCore I n ⊆ interior I := by
  intro x hx
  by_contra hn
  have he : 1/((n:ℝ)+1) ≤ dist x x := mem_iInter₂.mp hx.2 x hn
  rw [dist_self] at he
  exact (not_le.mpr (by positivity : 0 < 1/((n:ℝ)+1))) he
theorem innerCore_inc (I : Set ℝ) : Monotone (innerCore I) := by
  intro i j hij x hx
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  refine ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,mem_iInter₂.mpr ?_⟩
  intro y hy
  exact (one_div_le_one_div_of_le (by positivity) (add_le_add_left h 1)).trans
      (show 1/((i:ℝ)+1) ≤ dist x y from mem_iInter₂.mp hx.2 y hy)
theorem innerCore_union (I : Set ℝ) : ⋃ n, innerCore I n = interior I := by
  refine Subset.antisymm (iUnion_subset (innerCore_interior I)) ?_
  intro x hx
  obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp (isOpen_interior (s := I)) x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (max |x| (1/ε))
  refine mem_iUnion.mpr ⟨n,abs_le.mp (max_lt_iff.mp hn).1.le,mem_iInter₂.mpr ?_⟩
  intro y hy
  have hh : ε ≤ dist x y := le_of_not_gt fun h => hy (hε (Metric.mem_ball.mpr (by rwa [dist_comm])))
  apply le_trans _ hh
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ he).mp (max_lt_iff.mp hn).2]



end Wits.Gaussian.V14
