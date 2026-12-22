/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TraceRisk

@[expose] public section
/- S4.5 without the sign condition would give an arbitrarily large
   finite lower bound for any fixed risk at any positive gap. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.Trace
open Packet
set_option maxHeartbeats 1200000
theorem normal_floor (z : ℝ) (hz : z ∈ Icc (-2:ℝ) (-1)) : 1/36 ≤ φ 0 z := by
  have hu : 1 ≤ 4*unitFactor := by
    unfold unitFactor
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four,Real.sq_sqrt (by positivity : 0 < 2*Real.pi).le]
  have he : Real.exp (z^2/2) ≤ 9 := by
    apply (Real.exp_le_exp.mpr (show z^2/2 ≤ 1+1 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)])).trans
    rw [Real.exp_add]
    have hb : Real.exp 1 ≤ 3 := by
      have hu := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
      have hv := pow_le_pow_left₀ (Real.exp_pos _).le hu 8
      rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(1/8) = 1 by norm_num] at hv
      exact hv.trans (by norm_num)
    nlinarith [Real.exp_pos 1]
  rw [φ,normalize,W,zero_sub,neg_sq,neg_div,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  linarith

theorem blow_up {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (ht' : t ≤ 1/2) :
    1/(144*t) ≤ lower g (-(1+g*t)) (-1) := by
  let p := -(1+g*t)
  let f := fun z => φ 0 z*(barrier (trial g p (-1) z) (-z))^2
  have h1 (z : ℝ) (hz : z ∈ Icc (-5:ℝ) (-1)) :
      p+Real.exp (g*(z-(-1))) < 0 := by
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hz.2))
    unfold p
    linarith [mul_pos hg ht]
  have h2 : ContinuousOn f (Icc (-5) (-1)) := by
    have htr : ContinuousOn (trial g p (-1)) (Icc (-5) (-1)) :=
      continuousOn_const.div (by fun_prop) (fun z hz => (h1 z hz).ne)
    have hr : ∀ z ∈ Icc (-5:ℝ) (-1), (0.734:ℝ)*(-z) ≠ 0 :=
      fun z hz => by linarith [hz.2]
    unfold f barrier φ gaussianPDFReal
    fun_prop (disch := exact hr)
  have hi : IntegrableOn f (Icc (-5) (-1)) volume := h2.integrableOn_Icc
  have hn (z : ℝ) : 0 ≤ f z := mul_nonneg (phi_pos _ _).le (sq_nonneg _)
  have hs : Icc (-1-t:ℝ) (-1) ⊆ Icc (-5:ℝ) (-1) :=
    Icc_subset_Icc (by linarith) le_rfl
  have he (z : ℝ) (hz : z ∈ Icc (-1-t:ℝ) (-1)) : 1/36*(1/(2*t))^2 ≤ f z := by
    have hm : 1/(2*t) ≤ trial g p (-1) z := by
      rw [trial,le_div_iff_of_neg (h1 z (hs hz)),div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
      unfold p
      linarith [Real.add_one_le_exp (g*(z-(-1))),
        mul_le_mul_of_nonneg_left hz.1 hg.le, sq_nonneg (g*t)]
    have hq : 1 ≤ 1/(2*t) := (one_le_div (by positivity)).mpr (by linarith)
    have hw : 1 ≤ -z*trial g p (-1) z := by nlinarith [hz.2]
    have hb : 1/(2*t) ≤ barrier (trial g p (-1) z) (-z) := by
      rw [barrier,max_eq_right (sub_nonpos.mpr hw)]
      simpa using (hm.trans (le_max_left _ (0:ℝ)))
    exact mul_le_mul (normal_floor z ⟨by linarith [hz.1],hz.2⟩)
      (pow_le_pow_left₀ (by positivity) hb 2) (by positivity) (phi_pos _ _).le
  have hc := setIntegral_mono_on (integrableOn_const (by simp))
    (hi.mono_set hs) measurableSet_Icc he
  have he' := setIntegral_mono_set hi (.of_forall hn) (Filter.Eventually.of_forall hs)
  apply le_of_eq_of_le _ (hc.trans he')
  simp only [setIntegral_const,Measure.real,Real.volume_Icc,smul_eq_mul]
  rw [show (-1:ℝ)-(-1-t) = t by ring, ENNReal.toReal_ofReal ht.le]
  field_simp
  ring

theorem no_unsigned_trace_bound {g u₀ : ℝ} (hg : 0 < g) (hu : 0 ≤ u₀) (V : ℝ) :
    ∃ p₀ : ℝ, p₀ < -1 ∧ g*p₀ ≤ u₀ ∧ V < lower g p₀ (-1) := by
  let t := 1/(144*(|V|+1))
  have ht : 0 < t := by unfold t; positivity
  have hu' : t ≤ 1/2 := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [abs_nonneg V]
  have hv : 1/(144*t) = |V|+1 := by
    unfold t
    field_simp
  refine ⟨-(1+g*t),by linarith [mul_pos hg ht],?_,?_⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith [mul_pos hg ht])).trans hu
  · exact lt_of_lt_of_le (by rw [hv]; linarith [le_abs_self V]) (blow_up hg ht hu')

theorem trace_failure (p : Parameters) {T : ℝ → ℝ} (hs : Measurable T)
    {g r u : ℝ} (hg : 0 < g) (hl : ∀ x < r, T x ≤ u-g) :
    ∃ p₀ : ℝ, p₀ < -1 ∧ g*p₀ ≤ U p.source (Iic r) T u (-1) ∧
      R (post (p.source.map T)) u < lower g p₀ (-1) := by
  have ha : p.source (Iic r) ≠ 0 := by
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h
  have hx := kept_upper ha hs hl (u+(-1))
  apply no_unsigned_trace_bound hg
  exact mul_nonneg (div_pos (P_pos ha hb hs _) (phi_pos _ _)).le (by linarith)
end Wits.Gaussian.Trace
