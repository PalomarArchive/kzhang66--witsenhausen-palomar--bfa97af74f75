/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffModel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

theorem within_length (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) : |x-y| ≤ |b-a| := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [uIcc_of_ge h] at hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem analytic (z : ℝ) : AnalyticAt ℝ (R (p.fit H.T)) z := by
  obtain ⟨B,hB,hc,hg⟩ := H.post_bound
  exact risk_analytic hc hB hg z
end Branch

end Wits.Gaussian.Spline.Off
