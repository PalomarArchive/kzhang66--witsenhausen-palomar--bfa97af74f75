/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineTheorem
public import Wits.WeightedCell

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

structure Mesh (a b : ℝ) (n : ℕ) where
  edge : ℕ → ℝ
  hn : 0 < n
  left : edge 0 = a
  right : edge n = b
  inc : ∀ i < n, edge i < edge (i+1)

namespace Mesh
variable (M : Mesh a b n)
def cell (i : ℕ) := Icc (M.edge i) (M.edge (i+1))
def width (i : ℕ) := M.edge (i+1)-M.edge i
def atZ (i : ℕ) (z : ℝ) := M.edge i+M.width i*(z+1/2)
def affine (P : ℝ → ℝ) := ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1,
    P (blend (M.edge i) (M.edge (i+1)) t) = blend (P (M.edge i)) (P (M.edge (i+1))) t

theorem positive (hi : i < n) : 0 < M.width i := sub_pos.mpr (M.inc i hi)
theorem ordered (h : i ≤ j) (hj : j ≤ n) : M.edge i ≤ M.edge j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (M.inc _ (by omega)).le

theorem node (hi : i ≤ n) : M.edge i ∈ Icc a b := by
  exact ⟨M.left.ge.trans (M.ordered (Nat.zero_le _) hi),(M.ordered hi le_rfl).trans M.right.le⟩
include M in
theorem ab : a < b :=
  M.left.ge.trans_lt ((M.inc _ M.hn).trans_le (M.node M.hn).2)

theorem subset (hi : i < n) : M.cell i ⊆ Icc a b :=
  Icc_subset_Icc (M.node hi.le).1 (M.node hi).2

theorem cover (hx : x ∈ Icc a b) : ∃ i < n, x ∈ M.cell i := by
  have he : ∃ j : ℕ, j < n ∧ x ≤ M.edge (j+1) := by
    refine ⟨n-1,by have := M.hn;omega,?_⟩
    rw [Nat.sub_add_cancel M.hn,M.right]
    exact hx.2
  let i := Nat.find he
  have hs : i < n ∧ x ≤ M.edge (i+1) := Nat.find_spec he
  refine ⟨i,hs.1,?_,hs.2⟩
  rcases Nat.eq_zero_or_pos i with h|h
  · rw [h,M.left];exact hx.1
  by_contra! hh
  have hl : i-1 < i := by omega
  apply Nat.find_min he hl
  rw [Nat.sub_add_cancel h]
  exact ⟨hl.trans hs.1,hh.le⟩

theorem coordinate (hi : i < n) (hx : x ∈ M.cell i) :
    ∃ t ∈ Icc (0:ℝ) 1, blend (M.edge i) (M.edge (i+1)) t = x := by
  have hp := M.positive hi
  refine ⟨(x-M.edge i)/M.width i,
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,(div_le_one hp).mpr (sub_le_sub_right hx.2 _)⟩,?_⟩
  unfold width at *
  unfold blend
  field_simp
  ring

theorem blend_mem (hi : i < n) (ht : t ∈ Icc (0:ℝ) 1) :
    blend (M.edge i) (M.edge (i+1)) t ∈ M.cell i := by
  have h := M.positive hi
  unfold width at h
  unfold blend
  constructor <;> nlinarith [ht.1,ht.2]

theorem z_eq (i : ℕ) (z : ℝ) :
    M.atZ i z = blend (M.edge i) (M.edge (i+1)) (z+1/2) := by
  unfold atZ width blend;ring
theorem z_mem (hi : i < n) (hz : z ∈ Icc (-(1:ℝ)/2) (1/2)) :
    M.atZ i z ∈ M.cell i := by
  rw [M.z_eq]
  exact M.blend_mem hi ⟨by linarith [hz.1],by linarith [hz.2]⟩
end Mesh

end Wits.Gaussian.Spline
