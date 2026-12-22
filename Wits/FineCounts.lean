/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

def share (N : ℕ) (S : ℝ → ℝ) (I : Set ℝ) := ((S '' I).ncard:ℝ)/(N:ℝ)
theorem image_finite (hl : levels N S) (I : Set ℝ) : (S '' I).Finite := by
  obtain ⟨A,_,ha⟩ := hl
  exact A.finite_toSet.subset (image_subset_iff.mpr (fun x _ => ha x))
theorem levels_count (hl : levels N S) (I : Set ℝ) : (S '' I).ncard ≤ N := by
  obtain ⟨A,hA,ha⟩ := hl
  rw [← ncard_coe_finset] at hA
  exact (ncard_le_ncard (show S '' I ⊆ (↑A : Set ℝ) from image_subset_iff.mpr (fun x _ => ha x)) A.finite_toSet).trans hA

theorem share_bound (hl : levels N S) (I : Set ℝ) : share N S I ∈ Icc (0:ℝ) 1 := by
  unfold share
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast levels_count hl I) (by positivity)⟩
theorem overlap_count (hm : Monotone S) (a b : ℝ) :
    (S '' Ioc a b ∩ S '' (Ioc a b)ᶜ).ncard ≤ 2 := by
  have h : S '' Ioc a b ∩ S '' (Ioc a b)ᶜ ⊆ {S a,S b} := by
    rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
    rcases le_or_gt y a with h|h
    · exact Or.inl (le_antisymm (he.ge.trans (hm h)) (hm hx.1.le))
    have hb := le_of_not_gt (fun h' => hy ⟨h,h'.le⟩)
    exact Or.inr (le_antisymm (hm hx.2) ((hm hb).trans he.le))
  apply (ncard_le_ncard h).trans
  apply (ncard_insert_le _ _).trans
  simp

theorem share_sum (hl : levels N S) (hm : Monotone S) (hn : 0 < N) (a b : ℝ) :
    share N S (Ioc a b)ᶜ ≤ 1-share N S (Ioc a b)+2/(N:ℝ) := by
  let I := Ioc a b
  have he := ncard_union_add_ncard_inter _ _ (image_finite hl I) (image_finite hl Iᶜ)
  rw [← image_union,union_compl_self] at he
  have h2 := overlap_count hm a b
  have h : (S '' I).ncard+(S '' Iᶜ).ncard ≤ N+2 := by
    rw [← he]
    exact Nat.add_le_add (levels_count hl _) h2
  have h' : ((S '' I).ncard:ℝ)+((S '' Iᶜ).ncard:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast h
  change share N S Iᶜ ≤ 1-share N S I+2/(N:ℝ)
  unfold share
  have hN : 0 < (N:ℝ) := by positivity
  field_simp
  linarith

end Wits.Gaussian.Fine
