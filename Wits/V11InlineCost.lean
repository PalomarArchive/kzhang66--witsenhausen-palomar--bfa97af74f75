/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineSignal
public import Wits.FullSequence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem exact_excess (hk : 0 < K) (hx : Integrable (fun x => x^2) μ)
    (ha : Admissible μ T h) :
    let d := hS μ T
    ∃ V, Measurable V ∧ (∀ x, Last K (R d) x (V x)) ∧ Admissible μ V d ∧
      J μ K T d - Jstar μ K =
        (∫ x, row K (R d) x (T x) - row K (R d) x (V x) ∂μ) + (J μ K V d - Jstar μ K) ∧
      0 ≤ J μ K V d - Jstar μ K := by
  rw [hS_eq μ ha.sig]
  obtain ⟨V,hv,hg,_⟩ := excess_formula hk hx ha
  refine ⟨V,hg.sig,hv,hg,?_,sub_nonneg.mpr (cost_lower hk hg)⟩
  have hf := fitted_admissible hx ha
  rw [J_row hf,J_row hg,integral_sub (row_int hf _) (row_int hg _)]
  ring

theorem receiver_comparison (hx : Integrable (fun x => x^2) μ)
    (ha : Admissible μ T h) (K : ℝ) :
    J μ K T (hS μ T) ≤ J μ K T h := (analytic_best_response hx ha K).2.2.2.1

theorem never_zero (t : ℝ) : charFun noise t ≠ 0 := by
  rw [noise,charFun_gaussianReal]
  exact Complex.exp_ne_zero _

theorem supporting_iff : Opt K F x a ↔ ∀ v, K*a^2+F a+2*K*x*(v-a) ≤ K*v^2+F v := by
  refine ⟨support_line,?_⟩
  intro hf v
  unfold row
  linarith only [hf v]

theorem common_support (ha : Opt K F x a) (hb : Opt K F x b) :
    K*a^2+F a+2*K*x*(b-a) = K*b^2+F b ∧ ∀ v, K*a^2+F a+2*K*x*(v-a) ≤ K*v^2+F v := by
  refine ⟨?_,support_line ha⟩
  linarith only [support_line ha b,support_line hb a]
end Inline

end Wits.Gaussian.V11
