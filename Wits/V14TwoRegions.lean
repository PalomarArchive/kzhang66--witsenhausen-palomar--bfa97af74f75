/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14RegionMass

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

theorem scale_tangent {m y d Z : ℝ} (hm : 0 < m) (hc : 0 < c)
    (h : ∀ w : ℝ, 0 ≤ w → tangent w z (d+Z) ≤ 720*y) :
    tangent c z (d/m + Z/m) ≤ 720 * (m^4 * y) := by
  have he : tangent c z (d/m+Z/m) = m^4 * tangent (c/m) z (d+Z) := by
    unfold tangent
    field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left (h _ (div_pos hc hm).le)
    (pow_nonneg hm.le 4)).trans (le_of_eq (by ring))

theorem PieceSequence.tile_rate (s : PieceSequence p T U Hs D) (hm : Tendsto M atTop atTop)
    (hI : MeasurableSet I) (j : ℕ) (ha : α ∈ Ioo (0:ℝ) 1) (hc : 0 < c) :
    ∃ N : ℕ, ∀ᶠ n in atTop,
      tangent c (α * tileMass p T I j) (cutShare (M n) (D n) I + N/(M n:ℝ)) ≤
      720 * ((M n:ℝ)^4 * ∫ x in I, lost p (U n) x) := by
  obtain ⟨N,hN⟩ := s.region_bound hI
    (Subset.trans inter_subset_right (innerCore_interior I j))
    (tile_compact T I j) (Subset.trans inter_subset_left (bendCore_curved T j)) ha
  refine ⟨N,?_⟩
  filter_upwards [hN,hm.eventually (eventually_gt_atTop 0)] with n hn hh
  exact scale_tangent (show 0 < (M n:ℝ) by exact_mod_cast hh) hc hn

theorem PieceSequence.two_tiles (s : PieceSequence p T U Hs D) (hm : Tendsto M atTop atTop)
    (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hI : MeasurableSet I) (j : ℕ) (ha : α ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hd' : 0 < d) :
    ∃ N R : ℕ, ∀ᶠ n in atTop,
      tangent c (α * tileMass p T I j) (cutShare (M n) (D n) I + N/(M n:ℝ)) +
      tangent d (α * tileMass p T Iᶜ j) (1-cutShare (M n) (D n) I + R/(M n:ℝ)) ≤
      720 * scale p M U Hs n := by
  obtain ⟨N,hN⟩ := s.tile_rate hm hI j ha hc
  obtain ⟨R,hR⟩ := s.tile_rate hm hI.compl j ha hd'
  refine ⟨N,R,?_⟩
  filter_upwards [hN,hR,hd] with n hn hr hh
  refine le_trans ?_ ((add_le_add hn hr).trans ?_)
  · exact add_le_add le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (share_le_compl hh I) _) (by positivity : 0 ≤ 4*d^5)) _)
  rw [← mul_add,← mul_add,integral_add_compl hI (s.gap n).1]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (s.gap n).2.2 (by positivity)) (by norm_num)

end Wits.Gaussian.V14
