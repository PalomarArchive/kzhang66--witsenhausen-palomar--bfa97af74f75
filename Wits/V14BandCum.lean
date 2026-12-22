/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14BandTail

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

def bandPart (p : Parameters) (q x : ℝ) (j : ℤ) :=
  bandWeight p q j * min (max (x - (j:ℝ)) 0) 1
def bandCum (p : Parameters) (q x : ℝ) := ∑' j, bandPart p q x j

theorem part_bounds (p : Parameters) (q x : ℝ) (j : ℤ) :
    0 ≤ bandPart p q x j ∧ bandPart p q x j ≤ bandWeight p q j :=
  ⟨mul_nonneg (band_eq p q j).1 (le_min (le_max_right _ _) zero_le_one),
    mul_le_of_le_one_right (band_eq p q j).1 (min_le_right _ _)⟩

theorem part_sum (p : Parameters) (q x : ℝ) : Summable (bandPart p q x) :=
  Summable.of_nonneg_of_le (fun j => (part_bounds p q x j).1)
    (fun j => (part_bounds p q x j).2) (band_series p q).1

theorem cum_bounds (p : Parameters) (q x : ℝ) : 0 ≤ bandCum p q x ∧
    bandCum p q x ≤ totalBands p q :=
  ⟨tsum_nonneg (fun j => (part_bounds p q x j).1),
    (part_sum p q x).tsum_le_tsum (fun j => (part_bounds p q x j).2) (band_series p q).1⟩

theorem cum_mono (p : Parameters) (q : ℝ) : Monotone (bandCum p q) := by
  intro a b hab
  exact (part_sum p q a).tsum_le_tsum (fun j =>
    mul_le_mul_of_nonneg_left (min_le_min (max_le_max (sub_le_sub_right hab _) le_rfl) le_rfl)
      (band_eq p q j).1) (part_sum p q b)

theorem cum_unit (p : Parameters) (q : ℝ) (ha : (j:ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ (j:ℝ)+1) :
    bandCum p q b - bandCum p q a = bandWeight p q j * (b-a) := by
  unfold bandCum
  rw [← (part_sum p q b).tsum_sub (part_sum p q a),tsum_eq_single j]
  · simp only [bandPart,max_eq_left (sub_nonneg.mpr ha),
      max_eq_left (sub_nonneg.mpr (ha.trans hab)),
      min_eq_left (show b-(j:ℝ) ≤ 1 by linarith),
      min_eq_left (show a-(j:ℝ) ≤ 1 by linarith)]
    ring
  · intro i hi
    apply sub_eq_zero.mpr
    rcases lt_or_gt_of_ne hi with h|h
    · have ht : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      have ha' : 1 ≤ max (a-(i:ℝ)) 0 := le_trans (by linarith) (le_max_left _ _)
      have hb' : 1 ≤ max (b-(i:ℝ)) 0 := le_trans (by linarith) (le_max_left _ _)
      rw [bandPart,bandPart,min_eq_right ha',min_eq_right hb']
    · have ht : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      rw [bandPart,bandPart,max_eq_right (show a-(i:ℝ) ≤ 0 by linarith),
        max_eq_right (sub_nonpos.mpr (hb.trans ht))]

end Wits.Gaussian.V14
