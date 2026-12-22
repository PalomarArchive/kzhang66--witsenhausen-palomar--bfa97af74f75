/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridConstruction

@[expose] public section
/- Appendix C. Translate a monotone signal in both directions.
   The common interior cancels in the Lebesgue integral. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Cutoff
set_option maxHeartbeats 1000000

def window (T : ℝ → ℝ) (a t : ℝ) :=
  (Icc (-a) a).indicator (fun x => T (x+t)-T (x-t))

theorem window_nn {T : ℝ → ℝ} (h : Monotone T) {t : ℝ} (ht : 0 ≤ t) (a x : ℝ) :
    0 ≤ window T a t x := by
  unfold window
  exact indicator_nonneg (fun y _ => sub_nonneg.mpr (h (by linarith : y-t ≤ y+t))) x

theorem window_int {T : ℝ → ℝ} (h : Monotone T) {a : ℝ} (_ha : 0 ≤ a) (t : ℝ)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : Integrable (window T a t) μ := by
  have h1 : Monotone (fun x => T (x+t)) := h.comp (monotone_id.add_const _)
  have h2 : Monotone (fun x => T (x-t)) := h.comp (fun _ _ hxy => sub_le_sub_right hxy t)
  rw [window,integrable_indicator_iff measurableSet_Icc]
  exact ((h1.monotoneOn _).integrableOn_isCompact isCompact_Icc).sub ((h2.monotoneOn _).integrableOn_isCompact isCompact_Icc)

theorem window_area {T : ℝ → ℝ} (h : Monotone T) {a t m : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hb : ∀ x, |x| ≤ a+t → |T x| ≤ m/2) : (∫ x, window T a t x) ≤ 2*t*m := by
  have h1 : Monotone (fun x => T (x+t)) := h.comp (monotone_id.add_const _)
  have h2 : Monotone (fun x => T (x-t)) := h.comp (fun _ _ hxy => sub_le_sub_right hxy t)
  rw [window,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_sub h1.intervalIntegrable h2.intervalIntegrable,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_sub_right]
  have hi (a b : ℝ) : IntervalIntegrable T volume a b := h.intervalIntegrable
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (-a-t) (-a+t)) (hi _ (a+t))
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hi (-a-t) (a-t)) (hi _ (a+t))
  have h5 : (∫ x in a-t..a+t, T x) ≤ ∫ _ in a-t..a+t, m/2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const ?_
    intro x hx
    exact (abs_le.mp (hb x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))).2
  have h6 : (∫ _ in -a-t..-a+t, -(m/2)) ≤ ∫ x in -a-t..-a+t, T x := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hi _ _) ?_
    intro x hx
    exact (abs_le.mp (hb x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))).1
  rw [intervalIntegral.integral_const,smul_eq_mul] at h5 h6
  linarith

variable (p : Parameters)
def maxDensity := (Real.sqrt (2*Real.pi*p.σ^2))⁻¹
theorem maxDensity_nn : 0 ≤ p.maxDensity := by unfold maxDensity;positivity

theorem window_source {T : ℝ → ℝ} (h : Monotone T) {a t m : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hb : ∀ x, |x| ≤ a+t → |T x| ≤ m/2) :
    (∫ x, window T a t x ∂p.source) ≤ p.maxDensity*(2*t*m) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (window_area h ha ht hb) p.maxDensity_nn)
  rw [source,integral_gaussianReal_eq_integral_smul p.Vpos,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((window_int h ha t volume).const_mul _) ?_
  · filter_upwards with x
    rw [smul_eq_mul]
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (window_nn h ht _ _)
  filter_upwards with x
  rw [smul_eq_mul]
  unfold ProbabilityTheory.gaussianPDFReal
  apply mul_le_mul_of_nonneg_right _ (window_nn h ht _ _)
  exact mul_le_of_le_one_right p.maxDensity_nn (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg p.σ))))

theorem optimal_lip {r : Bits} (hf : p.F r = p.optimum) {y z m : ℝ}
    (hy : |y| ≤ m) (hz : |z| ≤ m) : |p.d r y-p.d r z| ≤ (m+2*p.σ)^2*|y-z| := by
  obtain ⟨ha,hl,hu⟩ := p.decoded r
  have hc := le_antisymm (hl.trans hf.le) hu
  letI : IsProbabilityMeasure (p.source.map (p.T r)) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hi := (signal_moment p.source_moment.1 ha).2.1
  have hn := p.signal_norm ha (hc.le.trans ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2))
  rw [p.optimal_receiver hc]
  refine mv (fun t => (posterior_variance _ t).differentiableAt.hasDerivAt) ?_ hy hz
  intro t h
  obtain ⟨h1,h2⟩ := derivative_bound hi t
  rw [abs_of_nonneg h1]
  exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
end Wits.Gaussian.Parameters
