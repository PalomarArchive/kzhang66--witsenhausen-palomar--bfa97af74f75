/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14FiniteWeight
public import Wits.PinTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline Central
open Function
variable {p : Parameters} {a b l t v x y q ε c : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {M : Mesh a b n} {H : Branch p a b}

def meshCuts (M : Mesh a b n) := (Finset.Ioo 0 n).image M.edge

theorem mesh_count (M : Mesh a b n) : (meshCuts M).card+1 ≤ n := by
  have hh := Finset.card_image_le (f := M.edge) (s := Finset.Ioo 0 n)
  rw [Nat.card_Ioo] at hh
  have := M.hn
  unfold meshCuts
  omega

theorem mesh_cell (M : Mesh a b n) (hl : a ≤ l) (hlt : l < t) (ht : t ≤ b)
    (he : inside (meshCuts M) l t = ∅) :
    ∃ i < n, Icc l t ⊆ M.cell i := by
  obtain ⟨x,h1,h2⟩ := exists_between hlt
  obtain ⟨i,hi,hle,hri⟩ := M.cover ⟨hl.trans h1.le,h2.le.trans ht⟩
  refine ⟨i,hi,Icc_subset_Icc (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)⟩
  · have hp : 0 < i := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [M.left] at h
      exact not_le.mpr h hl)
    exact no_cut he ⟨h,hle.trans_lt h2⟩
      (Finset.mem_image.mpr ⟨i,Finset.mem_Ioo.mpr ⟨hp,hi⟩,rfl⟩)
  · have hp : i+1 < n := lt_of_le_of_ne hi (by
      intro hh
      rw [hh,M.right] at h
      exact not_le.mpr h ht)
    exact no_cut he ⟨h1.trans_le hri,h⟩
      (Finset.mem_image.mpr ⟨i+1,Finset.mem_Ioo.mpr ⟨by omega,hp⟩,rfl⟩)

theorem affine_mesh (ha : M.affine P) (hi : i < n) (hx : x ∈ M.cell i) :
    P x = V13.Inverse.secant (M.edge i) (M.edge (i+1))
      (P (M.edge i)) (P (M.edge (i+1))) x := by
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hx
  have hh := M.inc i hi
  have hu := sub_pos.mpr hh
  rw [ha i hi t ht]
  unfold V13.Inverse.secant blend
  field_simp
  ring

end Wits.Gaussian.V14
