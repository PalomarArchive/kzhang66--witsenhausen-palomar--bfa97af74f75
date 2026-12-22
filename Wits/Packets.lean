/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharedObservation

@[expose] public section
/- S3.6 in absolute coordinates, also used in S4. The retained population
   can be any measurable event of probability strictly between zero and one. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Wits.Gaussian.Packet
set_option maxHeartbeats 950000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : Set ℝ}
    {S d : ℝ → ℝ} {B : ℝ}

omit [IsProbabilityMeasure μ] in
theorem cond_integrable {f : ℝ → ℝ} (ha : μ A ≠ 0) (hf : Integrable f μ) :
    Integrable f (cond μ A) := hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr ha)

theorem split_avg (h : MeasurableSet A) (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = μ.real A*(∫ x, f x ∂cond μ A) + μ.real Aᶜ*(∫ x, f x ∂cond μ Aᶜ) := by
  have hx : μ.real A ≠ 0 := (ENNReal.toReal_pos ha (measure_ne_top _ _)).ne'
  have hy : μ.real Aᶜ ≠ 0 := (ENNReal.toReal_pos hb (measure_ne_top _ _)).ne'
  unfold Measure.real at *
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ hx,mul_inv_cancel₀ hy,one_mul,one_mul]
  exact (integral_add_compl h hf).symm

theorem moment_policy (hx : Integrable (fun x : ℝ => x^2) μ)
    (hs : Measurable S) (ht : Integrable (fun x => S x ^ 2) μ) (hd : Continuous d)
    (hb : 0 ≤ B) (hg : ∀ y, |d y| ≤ 2*|y|+B) :
    Admissible μ S d := by
  refine ⟨hs,hd.measurable,?_,product_integrable hs hd hb hg ?_⟩
  · apply ((ht.add hx).const_mul (2:ℝ)).mono' ((hs.sub measurable_id).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖(S x-x)^2‖ ≤ 2*((S x)^2+x^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (S x+x)]
  · apply ((ht.const_mul (18:ℝ)).add (integrable_const (2*(2+B)^2))).mono'
      (((R_cont hd hb hg).measurable.comp hs).aestronglyMeasurable)
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (R_nn _ _)]
    exact risk_quad hb hg _

def mass (μ : Measure ℝ) (A : Set ℝ) := μ.real A / μ.real Aᶜ
def kept (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) := (cond μ A).map S
def P (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) (y : ℝ) :=
  mass μ A * density (kept μ A S) y
def H (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) := post (kept μ A S)
def φ (v : ℝ) := gaussianPDFReal v 1
def harm (p q : ℝ) := p*q/(p+q)
def mean (p q u v : ℝ) := (p*u+q*v)/(p+q)
def excess (μ : Measure ℝ) (A : Set ℝ) (S d : ℝ → ℝ) (y : ℝ) :=
  P μ A S y*(d y-H μ A S y)^2
def L (μ : Measure ℝ) (A : Set ℝ) (S d : ℝ → ℝ) := ∫ y, excess μ A S d y
def mix (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) (v y : ℝ) :=
  mean (P μ A S y) (φ v y) (H μ A S y) v

theorem square (p q u v z : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    p*(z-u)^2 + q*(v-z)^2 =
      harm p q*(v-u)^2+(p+q)*(z-mean p q u v)^2 := by
  have hn : 0 < p+q := by linarith
  unfold harm mean
  field_simp
  ring

theorem phi_pos (v y : ℝ) : 0 < φ v y := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem mass_pos (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0) : 0 < mass μ A :=
  div_pos (ENNReal.toReal_pos ha (measure_ne_top _ _)) (ENNReal.toReal_pos hb (measure_ne_top _ _))

theorem P_pos (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0) (hs : Measurable S) (y : ℝ) :
    0 < P μ A S y := by
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept μ A S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  exact mul_pos (mass_pos ha hb) (density_pos _ _)

theorem mix_cont (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0) (hs : Measurable S) (v : ℝ) :
    Continuous (mix μ A S v) := by
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept μ A S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hf : Continuous (φ v) := by unfold φ gaussianPDFReal; fun_prop
  have hh : Continuous (H μ A S) := post_cont _
  have hp : Continuous (P μ A S) := by
    unfold P
    simp_rw [density_eq]
    exact continuous_const.mul (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun y => (Zderiv _ y).continuousAt))
  exact ((hp.mul hh).add (hf.mul continuous_const)).div (hp.add hf)
    fun y => (add_pos (P_pos ha hb hs y) (phi_pos v y)).ne'

theorem mix_growth (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0) (hs : Measurable S)
    (hi : Integrable (fun x => S x^2) μ) (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |mix μ A S v y| ≤ 2*|y|+C := by
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept μ A S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have ht : Integrable (fun x => x^2) (kept μ A S) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable; fun_prop)
      hs.aemeasurable).mpr (cond_integrable ha hi)
  let c := Real.sqrt (∫ x, x^2 ∂kept μ A S)
  have h0 : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨c+|v|,by positivity,fun y => ?_⟩
  have hh : |H μ A S y| ≤ 2*|y|+c := post_growth ht y
  have hp := P_pos ha hb hs y
  have hq := phi_pos v y
  rw [mix,mean,abs_div,abs_of_pos (add_pos hp hq),div_le_iff₀ (add_pos hp hq)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq]
  linarith [mul_le_mul_of_nonneg_left hh hp.le, mul_nonneg hp.le (abs_nonneg v),
    mul_nonneg hq.le (show 0 ≤ 2*|y|+c by positivity)]

theorem excess_int (ha : μ A ≠ 0) (hd : Admissible (cond μ A) S d) :
    Integrable (excess μ A S d) := by
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept μ A S) := (Measure.isProbabilityMeasure_map_iff hd.sig.aemeasurable).mpr inferInstance
  have he := (proj_integrable (μ := kept μ A S) hd.recv (law_risk hd).1).const_mul (mass μ A)
  apply he.congr
  filter_upwards with y
  unfold excess P H kept
  ring

theorem retained_formula (ha : μ A ≠ 0) (hx : Integrable (fun x : ℝ => x^2) μ)
    (hd : Admissible (cond μ A) S d) (K : ℝ) :
    mass μ A*J (cond μ A) K S d =
    mass μ A*J (cond μ A) K S (H μ A S)+L μ A S d := by
  letI := cond_isProbabilityMeasure ha
  rw [projection_formula (cond_integrable ha hx) hd,mul_add]
  apply congrArg (fun z => mass μ A * J (cond μ A) K S (H μ A S) + z)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold excess P H kept
  ring
end Wits.Gaussian.Packet
