/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridConstruction
public import Wits.V11InlineCauchy
public import Wits.V11InlineScale

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
theorem scale_measurable {r : ℝ} (hr : 0 < r) :
    Measurable (rescale r T) ↔ Measurable T := by
  have hm (u : ℝ) (S : ℝ → ℝ) (hs : Measurable S) : Measurable (rescale u S) :=
    (hs.comp (measurable_const.mul measurable_id)).div_const _
  exact ⟨fun h => (restore_policy hr T) ▸ hm _ _ h,hm r T⟩

def stages (ε : ℝ) := ⌈Real.logb 2 (1/ε)⌉₊

theorem stage_precision {ε : ℝ} (he : 0 < ε) : (1/2:ℝ)^stages ε ≤ ε := by
  have h : Real.logb 2 (1/ε) ≤ (stages ε:ℝ) := Nat.le_ceil _
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast,
    div_le_iff₀ he] at h
  rw [div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm ε]
  exact h

theorem stage_cost {ε : ℝ} (he : 0 < ε) {plan : p.Plan} (w : plan.Output) :
    let q := stages ε
    let r := Machine.run w.scores (q+1)
    0 ≤ p.cost (w.S q r) (w.h q r)-p.optimum ∧
      p.cost (w.S q r) (w.h q r)-p.optimum ≤ ε := by
  obtain ⟨hl,ho,hh,hg⟩ := w.finite_search_bounds (stages ε)
  rw [pow_succ] at hg
  exact ⟨sub_nonneg.mpr ho,by linarith only [hl,ho,hh,hg,stage_precision he,he]⟩

theorem all_choices (p : Parameters) (r : Bits) {v : ℝ}
    (hv : Opt (p.k^2) (R (p.d r)) x v) :
    row (p.k^2) (R (p.d r)) x v ≤ p.k^2*x^2+(2+2*(p.σ+1))^2 ∧ |v| ≤ 2*|x|+p.D := by
  have hσ := p.hs
  have hk := p.hk
  have h1 : R (p.d r) 0 ≤ (2+2*(p.σ+1))^2 := R_zero (by positivity) (trial_bound p.hs _)
  have h2 : row (p.k^2) (R (p.d r)) x v ≤ p.k^2*x^2+(2+2*(p.σ+1))^2 := by
    apply (hv 0).trans
    unfold row
    linarith
  refine ⟨h2,growth p.Kpos (R_nn (p.d r) v) (by unfold D;positivity) ?_⟩
  apply h2.trans_eq
  unfold D
  field_simp
end Inline

end Wits.Gaussian.V11
