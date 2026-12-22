/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideDominate
public import Wits.ResolutionCost

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def move (p : Parameters) (S : ℝ → ℝ) (a z : ℝ) := (S (p.σ*z)-p.σ*z)/a
def good (p : Parameters) (S : ℝ → ℝ) (a : ℝ) :=
  {z : ℝ | R (p.fit S) (S (p.σ*z)) ≤ 2*K a*a^4}
def amount (p : Parameters) (S h : ℝ → ℝ) (a : ℝ) := p.cost S h/(p.k^2*a^2)
def first (p : Parameters) (S : ℝ → ℝ) (a : ℝ) :=
  (∫ x, (S x-x)^2 ∂p.source)/a^2
def second (p : Parameters) (S h : ℝ → ℝ) (a : ℝ) :=
  (∫ q, squareErr S h q ∂p.source.prod noise)/(p.k^2*a^2)

theorem decompose (p : Parameters) (S h : ℝ → ℝ) (a : ℝ) :
    amount p S h a = first p S a + second p S h a ∧ 0 ≤ second p S h a := by
  constructor
  · unfold amount first second cost J
    rw [add_div,mul_div_mul_left _ _ p.Kpos.ne']
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)

theorem first_formula (ha : Admissible p.source S h) (a : ℝ) :
    Integrable (fun z => move p S a z ^ 2) noise ∧
    (∫ z, move p S a z ^ 2 ∂noise) = first p S a := by
  have hi := ha.effort
  rw [← rescaled p] at hi
  have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
  simp only [move,div_pow,first]
  refine ⟨(hi.comp_measurable hm).div_const _,?_⟩
  rw [integral_div,← rescaled p,integral_map hm.aemeasurable hi.aestronglyMeasurable]

theorem move_meas (ha : Measurable S) (a : ℝ) (p : Parameters) : Measurable (move p S a) := by
  unfold move
  fun_prop

theorem good_meas (ha : Admissible p.source S h) (a : ℝ) : MeasurableSet (good p S a) := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (R (p.fit S)) := posterior_risk_cont (signal_moment p.source_moment.1 ha).2.1
  exact measurableSet_le (hc.measurable.comp (ha.sig.comp
    (measurable_const.mul measurable_id))) measurable_const

theorem finite (ha : Admissible p.source S h) :
    Measurable (p.fit S) ∧ ∀ u, riskFinite (p.fit S) u := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  exact ⟨(post_cont _).measurable, R_integrable (post_cont _) (Real.sqrt_nonneg _)
    (post_growth (signal_moment p.source_moment.1 ha).2.1)⟩
end Wits.Gaussian.Wide
