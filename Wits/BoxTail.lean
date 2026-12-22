/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxRounding

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
def val (x : ℤ) : ℝ := x/(unit:ℝ)
def P : ℤ := prec
def half : ℤ := 500000000000000
def cap : ℕ := 600000
def leftQ (n : ℕ) : ℤ := if n ≤ cap then half - (hi true n:ℤ) else 0
def rightQ (n : ℕ) : ℤ := half - (lo true (min n cap):ℤ)
def lowerQ (u : ℤ) : ℤ := if u < 0 then P-rightQ u.natAbs else leftQ u.natAbs
def upperQ (u : ℤ) : ℤ := if u < 0 then P-leftQ u.natAbs else rightQ u.natAbs
def phiLow (u : ℤ) : ℤ := lo false u.natAbs

theorem prec_real : 0 < (P:ℝ) := by unfold P;exact_mod_cast prec_pos
theorem unit_real : 0 < (unit:ℝ) := by exact_mod_cast unit_pos

theorem val_mag (u : ℤ) : |val u| = point u.natAbs := by
  simp only [val,point,abs_div,abs_of_pos unit_real,Nat.cast_natAbs,Int.cast_abs]

theorem bell_lo (u : ℤ) :
    (phiLow u:ℝ) ≤ (P:ℝ)*bell (val u) := by
  have h : bell (val u) = bell (point u.natAbs) := by
    rw [← val_mag]
    rcases le_total 0 (val u) with ha|ha
    · rw [abs_of_nonneg ha]
    rw [abs_of_nonpos ha,bell_neg]
  rw [h,bell_eq,phiLow,Int.cast_natCast,P,Int.cast_natCast]
  exact (rounded false _).1

theorem Q_right (n : ℕ) :
    (leftQ n:ℝ) ≤ (P:ℝ)*Q (point n) ∧ (P:ℝ)*Q (point n) ≤ (rightQ n:ℝ) := by
  have hh : (half:ℝ) = (prec:ℝ)/2 := by norm_num [prec,half]
  have hu (m : ℕ) : (P:ℝ)*Q (point m) ≤ (half:ℝ)-(lo true m:ℝ) := by
    rw [hh,P,Int.cast_natCast,Q_area (point_nn m)]
    linarith only [(rounded true m).1]
  constructor
  · by_cases h : n ≤ cap
    · rw [leftQ,if_pos h,Int.cast_sub,Int.cast_natCast,hh,P,Int.cast_natCast,Q_area (point_nn n)]
      linarith only [(rounded true n).2]
    rw [leftQ,if_neg h,Int.cast_zero]
    exact mul_nonneg prec_real.le (Q_nn _)
  rw [rightQ,Int.cast_sub,Int.cast_natCast]
  apply le_trans _ (hu (min n cap))
  apply mul_le_mul_of_nonneg_left _ prec_real.le
  exact measureReal_mono (Set.Ici_subset_Ici.mpr (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left _ _)) unit_real.le))

theorem Q_box (u : ℤ) :
    (lowerQ u:ℝ) ≤ (P:ℝ)*Q (val u) ∧ (P:ℝ)*Q (val u) ≤ (upperQ u:ℝ) := by
  have h := Q_right u.natAbs
  by_cases h0 : u < 0
  · have he : val u = -point u.natAbs := by
      rw [← val_mag,val,abs_of_neg (div_neg_of_neg_of_pos (show (u:ℝ)<0 by exact_mod_cast h0) unit_real),neg_neg]
    rw [he,Q_neg,lowerQ,upperQ,if_pos h0,if_pos h0,Int.cast_sub,Int.cast_sub]
    constructor <;> linarith only [h.1,h.2]
  have he : val u = point u.natAbs := by
    rw [← val_mag,val,abs_of_nonneg (div_nonneg (Int.cast_nonneg (le_of_not_gt h0)) unit_real.le)]
  rw [he,lowerQ,upperQ,if_neg h0,if_neg h0]
  exact h

end Wits.Gaussian.TableBound
