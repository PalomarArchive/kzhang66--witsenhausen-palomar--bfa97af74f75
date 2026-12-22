/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSlice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

theorem band_mass (x y : ℝ) :
    (∫ t in band x y, |t-x|) = (y-x)^2/2 := by
  rcases le_total x y with h|h
  · rw [band,min_eq_left h,max_eq_right h,←intervalIntegral.integral_of_le h]
    have he : (∫ t in x..y, |t-x|) = ∫ t in x..y, t-x :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le h]
        exact fun _ ht => abs_of_nonneg (sub_nonneg.mpr ht.1))
    rw [he,intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      intervalIntegrable_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [band,min_eq_right h,max_eq_left h,←intervalIntegral.integral_of_le h]
  have he : (∫ t in y..x, |t-x|) = ∫ t in y..x, x-t :=
    intervalIntegral.integral_congr (by
      rw [uIcc_of_le h]
      exact fun _ ht => abs_sub_comm _ _ |>.trans (abs_of_nonneg (sub_nonneg.mpr ht.2)))
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring
end Inverse

end Wits.Gaussian.V13
