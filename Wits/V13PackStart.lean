/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackPair
public import Wits.V13PackHeat

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem start (hd : 0 < d) (hh : 0 ≤ h) (hr : Rel P d h x y) (c : ℝ) :
    W (grid d) c y ≤ W P c x + 2*d*h := by
  by_cases hp : P.Nonempty
  · have hl : infDist y (grid d)-2*h ≤ infDist x P := by
      apply (le_infDist hp).mpr
      intro a ha
      rw [Real.dist_eq]
      linarith [hr a ha]
    have he : (infDist y (grid d))^2 ≤ (infDist x P)^2 + 2*d*h := by
      have hw := grid_le hd y
      have hu : 0 ≤ infDist y (grid d) := infDist_nonneg
      linarith only [sq_nonneg (infDist y (grid d)-infDist x P),
        mul_le_mul_of_nonneg_left hl hu, mul_le_mul_of_nonneg_right hw hh]
    unfold W
    rw [if_pos (grid_nn d),if_pos hp,← min_add_add_right]
    exact le_min ((min_le_left _ _).trans he)
      ((min_le_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  have hx : W P c x = c := by rw [W,if_neg hp]
  rw [hx]
  exact (cap_upper _ _ _).trans (le_add_of_nonneg_right (by positivity))
end Wits.Gaussian.V13.Fin.Pack
