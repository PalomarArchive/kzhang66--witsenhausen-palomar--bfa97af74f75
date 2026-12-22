/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralFirst
public import Wits.Qualitative

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
theorem strip_mass : 0.63 < 4*(∫ x in (3:ℝ)..6, lo x) := by
  let A : ℝ := 2*4.998^2
  let F := fun x : ℝ => 0.3989/5.002 * (x-x^3/(3*A)+x^5/(10*A^2)-x^7/(42*A^3))
  have hd (x : ℝ) : HasDerivAt F (lo x) x := by
    have h := hasDerivAt_id' x
    unfold F lo
    convert (((h.sub ((h.pow 3).div_const (3*A))).add
      ((h.pow 5).div_const (10*A^2))).sub ((h.pow 7).div_const (42*A^3))).const_mul
      (0.3989/5.002) using 1
    unfold A
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (lo_cont.intervalIntegrable _ _)]
  norm_num [F,A]

def strip (f : ℝ → ℝ) (x : ℝ) := f (-x)+f (6-x)+(f (x-6)+f x)

theorem integral_strip (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (3:ℝ)..6, strip f x) = ∫ x in (-6:ℝ)..6, f x := by
  have h1 : Continuous (fun x : ℝ => f (-x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => f (6-x)) := by fun_prop
  have h3 : Continuous (fun x : ℝ => f (x-6)) := by fun_prop
  have h12 : Continuous (fun x : ℝ => f (-x)+f (6-x)) := h1.add h2
  have h34 : Continuous (fun x : ℝ => f (x-6)+f x) := h3.add hf
  unfold strip
  rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _) (h34.intervalIntegrable _ _),
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_add (h3.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_right,sub_self,show (6:ℝ)-3 = 3 by norm_num,
    show (3:ℝ)-6 = -3 by norm_num,add_add_add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]



variable {p : Parameters} {S h : ℝ → ℝ}
theorem strip_density (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    {x : ℝ} (hx : x ∈ Icc (-6:ℝ) 6) : 0.038 ≤ dens p x := by
  have he : x^2 ≤ (6:ℝ)^2 := by nlinarith [hx.1,hx.2]
  exact le_trans (by norm_num [lo]) (lo_density hs hs' he)

theorem to_density {f : ℝ → ℝ} (hi : Integrable f p.source) :
    Integrable (fun x => dens p x*f x) ∧
    (∫ x, dens p x*f x) = (∫ x, f x ∂p.source) := by
  rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi
  refine ⟨hi,?_⟩
  rw [source,integral_gaussianReal_eq_integral_smul p.Vpos]
  rfl

theorem local_cost (ha : Admissible p.source S h) :
    (∫ x in (-6:ℝ)..6, bill p S x) ≤ p.cost S (p.fit S) := by
  have hf : Admissible p.source S (p.fit S) := fitted_admissible p.source_moment.1 ha
  have hi : Integrable (Remote.score p S (p.fit S)) p.source := row_int hf _
  obtain ⟨h1,h2⟩ := to_density hi
  have hh : (∫ x, bill p S x) = p.cost S (p.fit S) := h2.trans (J_row hf (p.k^2)).symm
  rw [← hh,intervalIntegral.integral_of_le (by norm_num : (-6:ℝ) ≤ 6)]
  exact setIntegral_le_integral h1 (.of_forall fun x =>
    mul_nonneg (gaussianPDFReal_nonneg ..) (nonnegative p S x))

theorem bill_smooth (ha : Admissible p.source S h) (hc : Continuous S) :
    Continuous (bill p S) := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hr : Continuous (R (p.fit S)) := posterior_risk_cont (signal_moment p.source_moment.1 ha).2.1
  have hd : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  unfold bill Remote.score row
  fun_prop
end Wits.Gaussian.Gain
