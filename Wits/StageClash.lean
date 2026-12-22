/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StagePhase

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)

def area (d ρ : ℝ) := primitive d (d/2+ρ)-primitive d (d/2-ρ)
theorem area_limit (hr : 0 < ρ) : Tendsto (fun d => area d ρ) atTop (𝓝 Real.pi) := by
  have h1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (half_pos hr)))
  have h2 := (Real.continuous_arctan.tendsto 0).comp
    (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (by linarith : -(ρ/2) < 0)))
  have ht := (h1.const_mul 2).sub (h2.const_mul 2)
  rw [Real.arctan_zero,show 2*(Real.pi/2)-2*0=Real.pi by ring] at ht
  apply ht.congr
  intro d
  simp only [Function.comp_apply,id_eq,area,primitive,tilt]
  ring_nf

theorem continuous_clash (d : ℝ) : Continuous (clash d) := by
  simp_rw [funext (clash_eq d)]
  unfold gate tangent tilt
  fun_prop (disch:=intro;positivity)

theorem clash_int (d l u : ℝ) : IntegrableOn (clash d) (Ioc l u) :=
  ((continuous_clash d).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem tangent_int (d l u : ℝ) : IntegrableOn (tangent d) (Ioc l u) := by
  have h : Continuous (tangent d) := by unfold tangent tilt;fun_prop (disch:=intro;positivity)
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem clash_high (hd : 0 < d) :
    (∫ z in Ioc 0 d, clash d z) ≤ d * bell (d/2)*Real.pi := by
  have hp := mul_pos hd (Resolution.bell_pos (d/2))
  have hi := (tangent_int d 0 d).const_mul (d*bell (d/2))
  apply le_trans (setIntegral_mono_on (clash_int d 0 d) hi measurableSet_Ioc ?_)
  · rw [integral_const_mul,tangent_area d _ _ hd.le]
    exact mul_le_mul_of_nonneg_left (phase_bound d _ _) hp.le
  intro z _
  rw [clash_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z-d/2)]))) (tangent_nn hd _)

theorem clash_low (hd : 0 < d) (hr : 0 < ρ) :
    d * bell (d/2) * exp (-(ρ^2)/2) * area d ρ ≤
      ∫ z in Ioc (d/2-ρ) (d/2+ρ), clash d z := by
  have hp := mul_pos hd (Resolution.bell_pos (d/2))
  rw [area,← tangent_area d _ _ (by linarith : d/2-ρ ≤ d/2+ρ),← integral_const_mul]
  apply setIntegral_mono_on ((tangent_int d _ _).const_mul _) (clash_int d _ _) measurableSet_Ioc
  intro z hz
  rw [clash_eq]
  apply mul_le_mul_of_nonneg_right _ (tangent_nn hd _)
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1.le) (sub_nonneg.mpr hz.2)])

end Wits.Gaussian.Stage
