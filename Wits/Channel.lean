/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GaussianRisk

@[expose] public section
/- The actual product channel and Eq. (2.2). μ is the law of X and the
   second coordinate under μ.prod noise is independent standard Gaussian. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 800000
def noise := gaussianReal 0 1
instance : IsProbabilityMeasure noise := by unfold noise; infer_instance
def squareErr (S h : ℝ → ℝ) (p : ℝ × ℝ) := (S p.1 - h (S p.1+p.2))^2
def weighted (S h : ℝ → ℝ) (x y : ℝ) := (S x-h y)^2 * gaussianPDFReal (S x) 1 y
def J (μ : Measure ℝ) (K : ℝ) (S h : ℝ → ℝ) :=
  K*(∫ x, (S x-x)^2 ∂μ) + ∫ p, squareErr S h p ∂μ.prod noise
structure Admissible (μ : Measure ℝ) (S h : ℝ → ℝ) : Prop where
  sig : Measurable S
  recv : Measurable h
  effort : Integrable (fun x => (S x-x)^2) μ
  est : Integrable (squareErr S h) (μ.prod noise)
def Jstar (μ : Measure ℝ) (K : ℝ) :=
  sInf {c | ∃ S h, Admissible μ S h ∧ c = J μ K S h}

variable {S h : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ}

omit [IsProbabilityMeasure μ] in
theorem cost_lower (hk : 0 < K) (ha : Admissible μ S h) : Jstar μ K ≤ J μ K S h := by
  unfold Jstar
  refine csInf_le ?_ ⟨S,h,ha,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨U,d,_,rfl⟩
  exact add_nonneg (mul_nonneg hk.le (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

theorem J_row (ha : Admissible μ S h) (K : ℝ) :
    J μ K S h = ∫ x, row K (R h) x (S x) ∂μ := by
  unfold J row
  have hi : Integrable (fun x => R h (S x)) μ := ha.est.integral_prod_left
  rw [integral_add (ha.effort.const_mul _) hi,integral_const_mul,integral_prod _ ha.est]
  rfl

theorem translated (u : ℝ) (hm : Measurable h) :
    R h u = ∫ y, (u-h y)^2 * gaussianPDFReal u 1 y := by
  let g := fun y => (u-h y)^2
  have hg : Measurable g := (measurable_const.sub hm).pow_const 2
  have e := integral_map (φ := fun z : ℝ => u+z) (μ := noise) (measurable_const.add measurable_id : Measurable (fun z : ℝ => u+z)).aemeasurable
    hg.aestronglyMeasurable
  unfold noise at e
  rw [gaussianReal_map_const_add,zero_add,integral_gaussianReal_eq_integral_smul one_ne_zero] at e
  exact e.symm.trans (integral_congr_ae (.of_forall fun y => by dsimp only; rw [smul_eq_mul,mul_comm]))

theorem translated_int (u : ℝ) (hm : Measurable h)
    (hi : Integrable (fun z => (u-h (u+z))^2) noise) :
    Integrable (fun y => (u-h y)^2 * gaussianPDFReal u 1 y) := by
  let g := fun y => (u-h y)^2
  have hg : Measurable g := (measurable_const.sub hm).pow_const 2
  have he : Integrable g (Measure.map (fun z => u+z) noise) :=
    (integrable_map_measure hg.aestronglyMeasurable (measurable_const.add measurable_id).aemeasurable).mpr hi
  unfold noise at he
  rw [gaussianReal_map_const_add,zero_add,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun x => ENNReal.ofReal_lt_top)] at he
  apply he.congr
  refine .of_forall fun y => ?_
  dsimp only
  rw [smul_eq_mul,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),mul_comm]

theorem weighted_int (ha : Admissible μ S h) :
    Integrable (Function.uncurry (weighted S h)) (μ.prod volume) := by
  have hf : Measurable (Function.uncurry (weighted S h)) := by
    have hs := ha.sig
    have hm := ha.recv
    unfold Function.uncurry weighted gaussianPDFReal
    fun_prop
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ha.est.prod_right_ae] with x hx
    exact translated_int (S x) ha.recv hx
  · apply ha.est.integral_prod_left.congr
    refine .of_forall fun x => ?_
    change R h (S x) = ∫ y, ‖weighted S h x y‖
    rw [translated _ ha.recv]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weighted S h x y from
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))]; rfl)

omit [IsProbabilityMeasure μ] in
theorem law_density (hs : Measurable S) (h : ℝ → ℝ) (y : ℝ) :
    densityLoss (μ.map S) h y = ∫ x, weighted S h x y ∂μ := by
  unfold densityLoss weighted
  exact integral_map hs.aemeasurable (by apply Continuous.aestronglyMeasurable; unfold gaussianPDFReal; fun_prop)

theorem law_risk (ha : Admissible μ S h) :
    Integrable (densityLoss (μ.map S) h) ∧
    (∫ p, squareErr S h p ∂μ.prod noise) = risk (μ.map S) h := by
  have hi := weighted_int ha
  have he := funext (law_density (μ := μ) ha.sig h)
  refine ⟨he.symm ▸ hi.integral_prod_right,?_⟩
  unfold risk
  rw [he,← integral_integral_swap hi,integral_prod _ ha.est]
  exact integral_congr_ae (.of_forall fun x => translated (S x) ha.recv)
end Wits.Gaussian
