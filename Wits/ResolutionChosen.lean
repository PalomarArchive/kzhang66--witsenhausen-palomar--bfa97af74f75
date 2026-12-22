/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionTangent

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open Remote
variable {p : Parameters} {S h T : ℝ → ℝ} {a b C : ℝ}

theorem small_row (ha : Admissible p.source S h)
    (hm0 : (∫ z, S z ∂p.source) = 0) (hcost : p.cost S h ≤ p.k^2*p.σ^2) {x v : ℝ} (hv : Opt (p.k^2) (R h) x v) :
    row (p.k^2) (R h) x v ≤ p.k^2*(x^2+(2*p.σ)^2) := by
  have hi := p.first_moment ha
  have ht := (signal_moment p.source_moment.1 ha).1
  have hr : Integrable (fun z => R h (S z)) p.source := ha.est.integral_prod_left
  have hm : (∫ z, (S z)^2 ∂p.source) ≤
      2*((∫ z, (S z-z)^2 ∂p.source)+p.σ^2) := by
    have hg := (signal_moment p.source_moment.1 ha).2.2
    rwa [integral_map ha.sig.aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop),
      p.source_moment.2] at hg
  unfold cost J at hcost
  rw [integral_prod _ ha.est] at hcost
  change p.k^2*(∫ z, (S z-z)^2 ∂p.source)+(∫ z, R h (S z) ∂p.source) ≤ _ at hcost
  let f := fun z => p.k^2*((S z)^2-2*x*S z+x^2)+R h (S z)
  have hh : Integrable (fun z => (S z)^2-2*x*S z) p.source := ht.sub (hi.const_mul (2*x))
  have hg : Integrable (fun z => (S z)^2-2*x*S z+x^2) p.source := hh.add (integrable_const (x^2))
  have hf : Integrable f p.source := (hg.const_mul _).add hr
  have hb := integral_mono (integrable_const (row (p.k^2) (R h) x v)) hf (fun z => by
    change row (p.k^2) (R h) x v ≤ f z
    unfold f
    rw [show (S z)^2-2*x*S z+x^2 = (S z-x)^2 by ring]
    exact hv _)
  unfold f at hb
  rw [integral_add (hg.const_mul _) hr,integral_const_mul] at hb
  rw [integral_add hh (integrable_const _)] at hb
  rw [integral_sub ht (hi.const_mul _),integral_const_mul,hm0] at hb
  simp [Measure.real] at hb
  linarith [mul_le_mul_of_nonneg_left hm p.Kpos.le,
    integral_nonneg (μ := p.source) (f := fun z => R h (S z)) (fun z => R_nn _ _)]


theorem response_cont (ho : ∀ x, Opt (p.k^2) (R h) x (T x)) (hs : ∀ x, |T x| ≤ 2*|x|+2*p.σ) : Continuous (Remote.score p T h) := by
  rw [continuous_iff_continuousAt]
  intro x
  let L (y : ℝ) := Remote.score p T h x - p.k^2*|x-y| *(|x|+|y|+2*(2*|y|+2*p.σ))
  have hL : Tendsto L (𝓝 x) (𝓝 (Remote.score p T h x)) := by
    have hc : Continuous L := by unfold L;fun_prop
    simpa [L] using hc.tendsto x
  have hU : Continuous (fun y => row (p.k^2) (R h) y (T x)) := by unfold row;fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL (hU.tendsto x) ?_ (fun y => ho y (T x))
  intro y
  have hh : |x+y-2*T y| ≤ |x|+|y|+2*(2*|y|+2*p.σ) := by
    have he := abs_sub (x+y) (2*T y)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
    linarith only [he,hs y,abs_add_le x y]
  have hh' : p.k^2*(x-y)*(x+y-2*T y) ≤ p.k^2*|x-y| *(|x|+|y|+2*(2*|y|+2*p.σ)) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg p.k)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have he := ho x (T y)
  unfold L Remote.score row at *
  linarith only [he,hh']


def D (p : Parameters) (C : ℝ) := 1+(13+C^2)/p.k^2
theorem D_pos (p : Parameters) (C : ℝ) : 0 < D p C := by
  have := p.Kpos;unfold D;positivity

theorem state_compare (hc : Continuous h) (hm : Monotone h)
    (hg : ∀ y, |h y| ≤ 2*|y|+2*p.σ) {x y u v : ℝ}
    (hu : Opt (p.k^2) (R h) x u) (hv : Opt (p.k^2) (R h) y v) (huv : u ≤ v)
    (h1 : 3*|u|+2*p.σ ≤ C) (h2 : 3*|v|+2*p.σ ≤ C) :
    y-x ≤ D p C * (v-u) := by
  let F := fun t => (13+C^2)*(2*t)-deriv (R h) t
  have hs : 0 ≤ 2*p.σ := by linarith [p.hs]
  have hF (t : ℝ) : HasDerivAt F ((13+C^2)*2-deriv (deriv (R h)) t) t := by
    simpa only [mul_one] using! ((((hasDerivAt_id' t).const_mul (2:ℝ)).const_mul (13+C^2)).sub
      ((risk_analytic hc hs hg t).deriv.differentiableAt.hasDerivAt))
  have hf : Differentiable ℝ F := fun t => (hF t).differentiableAt
  have hmono : MonotoneOn F (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
    intro t ht
    obtain ⟨ht1,ht2⟩ := interior_subset ht
    have he : 3*|t|+2*p.σ ≤ C := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h];linarith [le_abs_self v]
      rw [abs_of_nonpos h];linarith [neg_le_abs u]
    rw [(hF t).deriv]
    linarith only [second_cap hc hm hs hg he]
  have hz := hmono (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hx := stationary hu (risk_analytic hc hs hg u).differentiableAt.hasDerivAt
  have hy := stationary hv (risk_analytic hc hs hg v).differentiableAt.hasDerivAt
  unfold D
  apply le_of_mul_le_mul_left _ p.Kpos
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ p.Kpos.ne']
  unfold F at hz
  linarith only [hx,hy,hz]

end Wits.Gaussian.Resolution
