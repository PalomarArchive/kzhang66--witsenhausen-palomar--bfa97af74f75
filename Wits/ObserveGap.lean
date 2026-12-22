/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveMass
public import Wits.CanonicalPoints
public import Wits.ShiftWindow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def budget (p : Parameters) := 2*p.σ+2/p.k
def delta (p : Parameters) (S d : ℝ → ℝ) := p.cost S d-p.optimum
def gap (p : Parameters) (S T : ℝ → ℝ) := distance (p.source.map S) (p.source.map T)
def D (p : Parameters) (S d T : ℝ → ℝ) :=
  delta p S d + cap (budget p)*gap p S T

theorem budget_pos (p : Parameters) : 0 < budget p := by
  have := p.hk;have := p.hs;unfold budget;positivity
theorem delta_nn (ha : Admissible p.source S d) : 0 ≤ delta p S d :=
  sub_nonneg.mpr (cost_lower p.Kpos ha)

theorem prior_budget (ha : Admissible p.source S d) (hc : delta p S d ≤ 1) :
    prior (p.source.map S) (budget p) := by
  obtain ⟨_,hi,hm⟩ := signal_moment p.source_moment.1 ha
  have ht : p.optimum ≤ p.k^2*p.σ^2 := (cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2
  have he : p.k^2*(∫ x, (S x-x)^2 ∂p.source) ≤ p.cost S d :=
    le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  rw [p.source_moment.2] at hm
  refine ⟨hi,Real.sqrt_le_iff.mpr ⟨(budget_pos p).le,?_⟩⟩
  apply le_of_mul_le_mul_left _ p.Kpos
  unfold delta at hc
  have hk := p.hk;have hs := p.hs
  have hid : p.k^2*(budget p)^2 = (2*p.k*p.σ+2)^2 := by
    unfold budget;field_simp
  rw [hid]
  linarith only [he,hc,ht,mul_le_mul_of_nonneg_left hm p.Kpos.le,mul_pos hk hs]

theorem change_receiver (ha : Admissible p.source S d)
    (hc : Continuous h) {B : ℝ} (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) :
    Admissible p.source S h := by
  have hs := (signal_moment p.source_moment.1 ha).1
  refine ⟨ha.sig,hc.measurable,ha.effort,product_integrable ha.sig hc hb hg ?_⟩
  apply ((hs.const_mul (18:ℝ)).add (integrable_const (2*(2+B)^2))).mono'
    (((R_cont hc hb hg).measurable.comp ha.sig).aestronglyMeasurable)
  refine .of_forall fun x => ?_
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (R_nn _ _)]
  exact risk_quad hb hg _

theorem admissible_obs (ha : Admissible p.source S d) (ht : Admissible p.source T h) :
    Admissible p.source S (p.fit T) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.sig.aemeasurable).mpr inferInstance
  exact change_receiver ha (post_cont _) (Real.sqrt_nonneg _)
    (post_growth (signal_moment p.source_moment.1 ht).2.1)

end Wits.Gaussian.Observe
