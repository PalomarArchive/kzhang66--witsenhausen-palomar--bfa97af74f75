/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14ComplexBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}

def tent (a : ℝ) (F : ℝ → ℝ) :=
  (∫ v in -a..0, (a+v)*F v) + (∫ v in (0:ℝ)..a, (a-v)*F v)

theorem tent_mass (a : ℝ) (c : ℝ) : tent a (fun _ => c) = a^2*c := by
  unfold tent
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_sub (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const, integral_id,integral_id]
  simp only [smul_eq_mul]
  ring

theorem tent_le {F : ℝ → ℝ} (ha : 0 ≤ a) (hf : Continuous F)
    (hu : ∀ x ∈ Icc (-a) a, F x ≤ b) : tent a F ≤ a^2*b := by
  rw [← tent_mass]
  have hn : -a ≤ 0 := neg_nonpos.mpr ha
  unfold tent
  apply add_le_add
  · apply intervalIntegral.integral_mono_on hn
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    exact mul_le_mul_of_nonneg_left (hu x ⟨hx.1,hx.2.trans ha⟩) (by linarith [hx.1])
  · apply intervalIntegral.integral_mono_on ha
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    exact mul_le_mul_of_nonneg_left (hu x ⟨hn.trans hx.1,hx.2⟩) (sub_nonneg.mpr hx.2)

theorem tent_identity {F G H : ℝ → ℝ} (a : ℝ)
    (hg : ∀ x, HasDerivAt H (G x) x) (hf : ∀ x, HasDerivAt G (F x) x)
    (hc : Continuous F) :
    tent a F = H a + H (-a) - 2*H 0 := by
  have hcg : Continuous G := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hl := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -a) (b := 0) (u := fun v => a+v) (u' := fun _ => 1) (v := G) (v' := F)
    (fun x _ => (hasDerivAt_id' x).const_add _) (fun x _ => hf x)
    intervalIntegrable_const (hc.intervalIntegrable _ _)
  have hr := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := a) (u := fun v => a-v) (u' := fun _ => -1) (v := G) (v' := F)
    (fun x _ => (hasDerivAt_id' x).const_sub _) (fun x _ => hf x)
    intervalIntegrable_const (hc.intervalIntegrable _ _)
  have he (x y : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := y) (f := H) (f' := G) (fun z _ => hg z) (hcg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,he] at hl hr
  rw [tent,hl,hr]
  ring

end Wits.Gaussian.V14
