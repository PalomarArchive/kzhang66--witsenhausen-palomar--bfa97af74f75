/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionFinite

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
theorem tail_integral (y u : ℝ) :
    IntegrableOn (gaussianPDFReal u 1) (Ici y) ∧
    (∫ z in Ici y, gaussianPDFReal u 1 z) = TableBound.Q (y-u) := by
  let f := (Ici y).indicator (fun _ => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator measurableSet_Ici
  have hf : (fun z => f (u+z)) = (Ici (y-u)).indicator (fun _ => (1:ℝ)) := by
    ext z
    simp only [f,indicator,mem_Ici,sub_le_iff_le_add,add_comm u z]
  have he : (fun z => f z*gaussianPDFReal u 1 z) = (Ici y).indicator (gaussianPDFReal u 1) := by
    ext z;by_cases h : z ∈ Ici y <;> simp [f,h]
  have hi := shift_iff u hm
  have hh := shift u hm
  rw [hf,he] at hi hh
  rw [integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one,
      integral_indicator measurableSet_Ici] at hh
  exact ⟨(integrable_indicator_iff measurableSet_Ici).mp (hi.mp
    ((integrable_const (1:ℝ)).indicator measurableSet_Ici)),hh.symm⟩

theorem tail_half {y : ℝ} (hy : 0 ≤ y) : TableBound.Q y ≤ Real.exp (-(y^2/2))*(1/2) := by
  obtain ⟨h1,he⟩ := tail_integral y 0
  obtain ⟨h2,hf⟩ := tail_integral y y
  rw [sub_zero] at he
  rw [sub_self,Q_zero] at hf
  rw [← he,← hf,← integral_const_mul]
  apply setIntegral_mono_on h1 (h2.const_mul _) measurableSet_Ici
  intro x hx
  change y ≤ x at hx
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [← mul_assoc,mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp];nlinarith

theorem mills {y : ℝ} (hy : 0 ≤ y) :
    (1+y)*TableBound.Q y/3 ≤ bell y := by
  have h1 : y*TableBound.Q y ≤ bell y := by
    rw [← moment_tail,TableBound.Q,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn measurableSet_Ici
    intro x hx
    exact hx
  have h2 : TableBound.Q y ≤ 2*bell y := by
    rw [bell_eq,Quad.shape]
    apply (tail_half hy).trans
    have hh : (0.3989:ℝ) < unitFactor := by simpa [unitFactor] using Cert.normalizer
    linarith only [mul_le_mul_of_nonneg_right hh.le (Real.exp_pos (-(y^2/2))).le,
      Real.exp_pos (-(y^2/2))]
  linarith

end Wits.Gaussian.Resolution
