/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Transport
public import Wits.SharedObservation
public import Wits.Stability
public import Wits.ActionMetric

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def prior (μ : Measure ℝ) (B : ℝ) := Integrable (fun u : ℝ => u^2) μ ∧
    Real.sqrt (∫ u, u^2 ∂μ) ≤ B
def size (y : ℝ) := 1+y^2
def distance (μ ν : Measure ℝ) := ∫ y, size y * |density μ y-density ν y|
def sc (μ : Measure ℝ) (y : ℝ) := post μ y-y
def L (μ : Measure ℝ) (y : ℝ) := scoreL (sc μ y) (deriv (post μ) y-1)
def cap (B : ℝ) := 12+8*B^2

variable {B : ℝ}
theorem dens_D (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    HasDerivAt (density μ) (density μ y*sc μ y) y := by
  have e : density μ = fun v => unitFactor * Z μ v := funext (density_eq μ)
  rw [e]
  convert (Zderiv μ y).const_mul unitFactor using 1
  unfold sc post
  have h := (Zpos μ y).ne'
  field_simp
theorem dct (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (density μ) :=
  continuous_iff_continuousAt.mpr fun y => (dens_D μ y).continuousAt
theorem sc_D (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    HasDerivAt (sc μ) (deriv (post μ) y-1) y :=
  (posterior_variance μ y).differentiableAt.hasDerivAt.sub (hasDerivAt_id' y)
theorem score_cap (h : prior μ B) (y : ℝ) :
    |sc μ y| ≤ |y|+B ∧ -1 ≤ deriv (post μ) y-1 ∧
    deriv (post μ) y-1 ≤ (|y|+B)^2-1 := by
  obtain ⟨h1,h2,h3⟩ := posterior_bound h.1 y
  obtain ⟨h4,h5⟩ := derivative_bound h.1 y
  have he := add_le_add_right h.2 |y|
  have hf := pow_le_pow_left₀ (by positivity) he 2
  unfold sc
  exact ⟨by nlinarith [h.2,Real.sqrt_nonneg (∫ u, u^2 ∂μ),abs_nonneg y],
    by linarith,by linarith⟩

theorem L_delta (h : prior μ B) (g : prior ν B) (y : ℝ) :
    |L ν y-L μ y| ≤ cap B * size y := by
  obtain ⟨ha,hb,hc⟩ := score_cap h y
  obtain ⟨hd,he,hf⟩ := score_cap g y
  exact score_bound ha hd hb he hc hf
theorem mass_int (h : prior μ B) :
    Integrable (fun y => size y*density μ y) ∧
    (∫ y, size y*density μ y) ≤ 3+2*B^2 := by
  have hz : Integrable (fun z : ℝ => z^2) noise := unit_second.1
  have hx : Integrable (fun w : ℝ × ℝ => w.1^2) (μ.prod noise) := by
    simpa using h.1.mul_prod (integrable_const (μ := noise) (1:ℝ))
  have hy : Integrable (fun w : ℝ × ℝ => w.2^2) (μ.prod noise) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod hz
  have hi : Integrable (fun w : ℝ × ℝ => 1+2*w.1^2+2*w.2^2) (μ.prod noise) :=
    ((integrable_const 1).add (hx.const_mul 2)).add (hy.const_mul 2)
  have he (w : ℝ × ℝ) : size (obs id w) ≤ 1+2*w.1^2+2*w.2^2 := by
    simp only [size,obs,id];linarith [sq_nonneg (w.1-w.2)]
  have hm : Measurable size := by unfold size;fun_prop
  have hv (y : ℝ) : 0 ≤ size y := by unfold size;positivity
  have hw : Integrable (fun w => size (obs id w)) (μ.prod noise) := by
    apply hi.mono' (by apply Measurable.aestronglyMeasurable;unfold obs;fun_prop)
    exact .of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hv _)];exact he w
  refine ⟨(obs_iff measurable_id hm hv).mp hw,?_⟩
  change (∫ y, size y*den μ id y) ≤ _
  rw [←obs_eq measurable_id hm hw]
  apply le_trans (integral_mono hw hi he)
  have ia : Integrable (fun w : ℝ × ℝ => 1+2*w.1^2) (μ.prod noise) :=
    (integrable_const 1).add (hx.const_mul 2)
  rw [integral_add ia (hy.const_mul 2),
    integral_add (integrable_const 1) (hx.const_mul 2),integral_const,integral_const_mul,
    integral_const_mul,integral_fun_fst (fun u : ℝ => u^2),integral_fun_snd (fun z : ℝ => z^2)]
  have ha := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2 2
  rw [Real.sq_sqrt (integral_nonneg fun u => sq_nonneg _)] at ha
  have h2 : (∫ z : ℝ, z^2 ∂noise) = 1 := unit_second.2
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,h2]
  linarith

end Wits.Gaussian.Observe
