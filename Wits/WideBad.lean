/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideSwitch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

def bad (p : Parameters) (T : ℝ → ℝ) (a M ε : ℝ) :=
  Icc (-M) M ∩ {z | ε ≤ excess p T a z}

theorem bad_meas (ht : T ∈ p.canonical) (a M ε : ℝ) : MeasurableSet (bad p T a M ε) := by
  have hm := ht.1.sig
  haveI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hr : Measurable (R (p.fit T)) :=
    (posterior_risk_cont (signal_moment p.source_moment.1 ht.1).2.1).measurable
  have hh := roof_test.cont.measurable
  apply measurableSet_Icc.inter
  apply measurableSet_le measurable_const
  unfold excess Remote.score row move
  fun_prop

theorem bad_finite (p : Parameters) (T : ℝ → ℝ) (a M ε : ℝ) :
    volume (bad p T a M ε) ≠ ⊤ :=
  ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne

theorem bad_volume (ht : T ∈ p.canonical) (a M : ℝ) (he : 0 < ε) :
    volume.real (bad p T a M ε) ≤ (∫ z, excess p T a z ∂noise)/(bell M*ε) := by
  have hi := (excess_int ht a).1
  have hj : Integrable (fun z => bell z*excess p T a z) := by
    rw [noise,gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi
    exact hi
  rw [le_div_iff₀ (mul_pos (Resolution.bell_pos M) he),← smul_eq_mul,← setIntegral_const,
      noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_trans _ (setIntegral_le_integral (s := bad p T a M ε) hj
    (.of_forall fun z => mul_nonneg (Resolution.bell_pos z).le (excess_bounds _ _ _ _).1))
  have hc : IntegrableOn (fun _ => bell M*ε) (bad p T a M ε) volume :=
    (integrableOn_const (ne_of_lt (lt_top_iff_ne_top.mpr (bad_finite p T a M ε))))
  apply setIntegral_mono_on hc hj.integrableOn (bad_meas ht a M ε)
  intro x hx
  have h : |x| ≤ M := abs_le.mpr hx.1
  have h' := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at h'
  have hm : bell M ≤ bell x := by
    rw [bell_eq,bell_eq,Quad.shape,Quad.shape]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) norm_pos.le
  exact mul_le_mul hm hx.2 he.le (Resolution.bell_pos x).le

theorem bad_limit (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical)
    (M : ℝ) (he : 0 < ε) :
    Tendsto (fun n => volume.real (bad (P n) (U n) (A n) M ε)) atTop (𝓝 0) := by
  have hh := (excess_limit hg hc).div_const (bell M*ε)
  rw [zero_div] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => ENNReal.toReal_nonneg) (fun n => bad_volume (hc n) _ M he)
end Wits.Gaussian.Wide
