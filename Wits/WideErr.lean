/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideGeometry

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
theorem decode_bound (hw : 0 < w) (t x z : ℝ) :
    (lattice w t x-lattice w t (lattice w t x+z))^2 ≤
    4*((Ici (w/2)).indicator (fun u => u^2) z + (Ici (w/2)).indicator (fun u => u^2) (-z)) := by
  by_cases hz : |z| < w/2
  · rw [decoded hw t x hz,sub_self]
    have ha (u) : 0 ≤ (Ici (w/2)).indicator (fun v => v^2) u := indicator_nonneg (fun _ _ => sq_nonneg _) _
    have := ha z
    have := ha (-z)
    norm_num
    positivity
  have hh := abs_sub_le (lattice w t x) (lattice w t x+z) (lattice w t (lattice w t x+z))
  rw [show lattice w t x-(lattice w t x+z) = -z by ring,abs_neg,abs_sub_comm (lattice w t x+z)] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) (hh.trans (by
    linarith [half_width hw t (lattice w t x+z)] : _ ≤ 2*|z|)) 2
  rw [sq_abs,mul_pow,sq_abs] at he
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz
    rw [indicator_of_mem (show z ∈ Ici (w/2) from le_of_not_gt hz),
      indicator_of_notMem (show -z ∉ Ici (w/2) from not_le.mpr (by linarith : -z < w/2))]
    linarith
  rw [abs_of_nonpos h] at hz
  rw [indicator_of_mem (show -z ∈ Ici (w/2) from le_of_not_gt hz),
      indicator_of_notMem (show z ∉ Ici (w/2) from not_le.mpr (by linarith : z < w/2))]
  linarith

end Wits.Gaussian.Wide
