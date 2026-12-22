/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14StateTraces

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

def gridCuts (p : Parameters) (B : ℝ → ℝ) (M : ℝ) :=
  (Finset.Icc ⌈-M⌉ ⌊M⌋).image fun j : ℤ => state p B (j:ℝ)

theorem grid_card (p : Parameters) (B : ℝ → ℝ) (hM : 0 ≤ M) :
    ((gridCuts p B M).card:ℝ) ≤ 2*M+1 := by
  have h1 : ⌈-M⌉ ≤ (0:ℤ) := Int.ceil_le.mpr (by simpa)
  have h2 : (0:ℤ) ≤ ⌊M⌋ := Int.le_floor.mpr (by simpa)
  refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
  rw [Int.card_Icc,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [Int.floor_le M,Int.le_ceil (-M)]

def stateCuts (p : Parameters) (q r : ℝ) (B : ℝ → ℝ)
    (hf : (discontinuities B r).Finite) :=
  hf.toFinset ∪ gridCuts p B (2*r+cap p q)

theorem cut_count (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hr : 0 ≤ r) (hf : (discontinuities B r).Finite) :
    ((stateCuts p q r B hf).card:ℝ)+1 ≤
      jumpConstant p q * (1+r)^2 + 4*r + 2*cap p q + 4 := by
  have hc := cap_pos p ((Real.sqrt_nonneg _).trans hm)
  have hg := grid_card p B (show 0 ≤ 2*r+cap p q by positivity)
  have hj := (jump_count h hm hr).2
  rw [Set.ncard_eq_toFinset_card _ hf] at hj
  unfold stateCuts
  refine le_trans (add_le_add_left (Nat.cast_le.mpr (Finset.card_union_le _ _)) _) ?_
  rw [Nat.cast_add]
  linarith

theorem no_cut (he : inside C l t = ∅) {v : ℝ} (hv : v ∈ Ioo l t) (hc : v ∈ C) :
    False := by
  have hh : v ∈ inside C l t := Finset.mem_filter.mpr ⟨hc,hv⟩
  rw [he] at hh
  simp at hh

theorem grid_hit (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hj : state p B (j:ℝ) ∈ Icc (-r) r) :
    state p B (j:ℝ) ∈ gridCuts p B (2*r+cap p q) := by
  have hh := abs_le.mp ((state_cap h hm (j:ℝ)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (abs_le.mpr hj) zero_le_two) _))
  exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr
    ⟨Int.ceil_le.mpr hh.1,Int.le_floor.mpr hh.2⟩,rfl⟩

end Wits.Gaussian.V14
