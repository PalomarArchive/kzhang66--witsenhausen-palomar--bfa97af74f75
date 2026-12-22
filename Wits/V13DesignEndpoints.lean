/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignBudget

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

open Refit
theorem endpoint_box (H : Response p A B) (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hab : a < b) (hr : Icc a b ⊆ Icc (-r) r)
    (hc : (∫ x in a..b, lineBill p A u v x) ≤ ∫ x in a..b, lineBill p A 0 0 x)
    (hz : r+2*Real.sqrt (boxBound p r q) < w) :
    ∀ x ∈ Icc a b, |u+v*x| < w := by
  intro x hx
  have hi := (four_mean u (v-1) hab hx).trans
    (mul_le_mul_of_nonneg_left (line_budget H hm hab hr hc) (by norm_num))
  have he : 0 ≤ boxBound p r q := by linarith [sq_nonneg (u+(v-1)*x)]
  have ht : |u+(v-1)*x| ≤ 2*Real.sqrt (boxBound p r q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt he];linarith only [hi]
  rw [show u+v*x = x+(u+(v-1)*x) by ring]
  exact (abs_add_le _ _).trans_lt ((add_le_add (abs_le.mpr (hr hx)) ht).trans_lt hz)
end Design

end Wits.Gaussian.V13
