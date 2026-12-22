/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Channel

@[expose] public section
/- From finite cost for Borel policies to admissibility of the posterior
   and of its optimal first-stage response. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 700000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S h : ℝ → ℝ} {B K : ℝ}

theorem risk_quad (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) :
    R h v ≤ 18*v^2 + 2*(2+B)^2 := by
  apply le_trans (b := (2+(3*(|v|+1-1)+B))^2)
  · rw [← major_mean]
    apply integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (major_integrable _)
    refine .of_forall fun z => ?_
    apply major_bound (by rw [add_sub_cancel_right]; positivity)
    rw [add_sub_cancel_right]
    linarith [abs_sub v (h (v+z)),hg (v+z),abs_add_le v z]
  · rw [add_sub_cancel_right]
    nlinarith [sq_nonneg (3*|v|-(2+B)),sq_abs v]

omit [IsProbabilityMeasure μ] in
theorem product_integrable (hs : Measurable S) (hc : Continuous h)
    (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (hr : Integrable (fun x => R h (S x)) μ) :
    Integrable (squareErr S h) (μ.prod noise) := by
  have hm : Measurable (squareErr S h) := by unfold squareErr; fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun x =>
    R_integrable hc hb hg (S x),?_⟩
  apply hr.congr
  refine .of_forall fun x => ?_
  change R h (S x) = ∫ z, ‖(S x-h (S x+z))^2‖ ∂noise
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  rfl

omit [IsProbabilityMeasure μ] in
theorem admissible_of_row (hk : 0 < K) (hs : Measurable S) (hc : Continuous h)
    (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hi : Integrable (fun x => row K (R h) x (S x)) μ) : Admissible μ S h := by
  refine ⟨hs,hc.measurable,?_,product_integrable hs hc hb hg ?_⟩
  · apply (hi.div_const K).mono' (((hs.sub measurable_id).pow_const 2).aestronglyMeasurable)
    refine .of_forall fun x => ?_
    change ‖(S x-x)^2‖ ≤ row K (R h) x (S x)/K
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),le_div_iff₀ hk]
    unfold row
    linarith [R_nn h (S x)]
  · apply hi.mono' (((R_cont hc hb hg).measurable.comp hs).aestronglyMeasurable)
    refine .of_forall fun x => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (R_nn h (S x))]
    exact le_add_of_nonneg_left (mul_nonneg hk.le (sq_nonneg _))

omit [IsProbabilityMeasure μ] in
theorem signal_moment (hx : Integrable (fun x : ℝ => x^2) μ) (ha : Admissible μ S h) :
    Integrable (fun x => (S x)^2) μ ∧ Integrable (fun u => u^2) (μ.map S) ∧
      (∫ u, u^2 ∂μ.map S) ≤ 2 * ((∫ x, (S x-x)^2 ∂μ) + ∫ x, x^2 ∂μ) := by
  have hd := (ha.effort.add hx).const_mul (2:ℝ)
  have hb (x : ℝ) : (S x)^2 ≤ 2*((S x-x)^2+x^2) := by nlinarith [sq_nonneg (S x-2*x)]
  have hi : Integrable (fun x => (S x)^2) μ := by
    apply hd.mono' (ha.sig.pow_const 2).aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb _
  have hm : Measurable (fun u : ℝ => u^2) := by fun_prop
  refine ⟨hi,(integrable_map_measure hm.aestronglyMeasurable ha.sig.aemeasurable).mpr hi,?_⟩
  rw [integral_map ha.sig.aemeasurable hm.aestronglyMeasurable,← integral_add ha.effort hx,
    ← integral_const_mul]
  exact integral_mono hi hd hb

theorem fitted_admissible (hx : Integrable (fun x : ℝ => x^2) μ) (ha : Admissible μ S h) :
    Admissible μ S (post (μ.map S)) := by
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨hs,hi,_⟩ := signal_moment hx ha
  let B := Real.sqrt (∫ u, u^2 ∂μ.map S)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hc := post_cont (μ.map S)
  have hg := post_growth hi
  refine ⟨ha.sig,hc.measurable,ha.effort,product_integrable ha.sig hc hb hg ?_⟩
  apply ((hs.const_mul (18:ℝ)).add (integrable_const (2*(2+B)^2))).mono'
    (((R_cont hc hb hg).measurable.comp ha.sig).aestronglyMeasurable)
  refine .of_forall fun x => ?_
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (R_nn _ _)]
  exact risk_quad hb hg _

/-- Equation (2.2) for the independent product channel and an arbitrary
    admissible pair. No density-integrability hypothesis is needed. -/
theorem projection_formula (hx : Integrable (fun x : ℝ => x^2) μ) (ha : Admissible μ S h) (K : ℝ) :
    J μ K S h = J μ K S (post (μ.map S)) +
      ∫ y, (h y-post (μ.map S) y)^2 * density (μ.map S) y := by
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  unfold J
  rw [(law_risk ha).2,(law_risk (fitted_admissible hx ha)).2,
    projection_integrated ha.recv (law_risk ha).1, add_assoc]

theorem refit (hx : Integrable (fun x : ℝ => x^2) μ) (ha : Admissible μ S h) (K : ℝ) :
    J μ K S (post (μ.map S)) ≤ J μ K S h := by
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  rw [projection_formula hx ha]
  exact le_add_of_nonneg_right (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (density_pos _ y).le)

theorem refit_eq (hx : Integrable (fun x : ℝ => x^2) μ) (ha : Admissible μ S h) (K : ℝ) :
    J μ K S h = J μ K S (post (μ.map S)) ↔ h =ᵐ[volume] post (μ.map S) := by
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  unfold J
  rw [(law_risk ha).2,(law_risk (fitted_admissible hx ha)).2,add_right_inj,
    equality_iff ha.recv (law_risk ha).1]
end Wits.Gaussian
