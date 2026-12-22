/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideVector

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

def tilt (d z : ℝ) := exp (d*(z-d/2)/2)
def tangent (d z : ℝ) := d*tilt d z/(1+tilt d z^2)
def primitive (d z : ℝ) := 2*arctan (tilt d z)
def clash (d z : ℝ) := d^2*bell z*bell (z-d)/(bell z+bell (z-d))
def gate (d z : ℝ) := exp (-((z-d/2)^2)/2)

theorem normal (z : ℝ) : bell z = unitFactor*exp (-(z^2)/2) := by
  rw [bell,normalize,W,zero_sub,neg_sq]

theorem tangent_deriv (d z : ℝ) : HasDerivAt (primitive d) (tangent d z) z := by
  unfold primitive tangent tilt
  convert ((((((hasDerivAt_id' z).sub_const (d/2)).const_mul d).div_const 2).exp).arctan.const_mul 2) using 1
  ring

theorem tilt_pos (d z : ℝ) : 0 < tilt d z := Real.exp_pos _
theorem tangent_nn (hd : 0 < d) (z : ℝ) : 0 ≤ tangent d z :=
  div_nonneg (mul_nonneg hd.le (tilt_pos d z).le) (by positivity)
theorem tangent_area (d l u : ℝ) (h : l ≤ u) :
    (∫ z in Ioc l u, tangent d z) = primitive d u - primitive d l := by
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => tangent_deriv d z)
      (by apply Continuous.intervalIntegrable; unfold tangent tilt; fun_prop (disch:=intro;positivity))]

theorem phase_bound (d l u : ℝ) : primitive d u - primitive d l ≤ Real.pi := by
  have hl := Real.arctan_strictMono.monotone (tilt_pos d l).le
  rw [Real.arctan_zero] at hl
  unfold primitive
  linarith [Real.arctan_lt_pi_div_two (tilt d u)]

theorem clash_eq (d z : ℝ) :
    clash d z = d * bell (d/2) * gate d z * tangent d z := by
  have h := tilt_pos d z
  have h1 : bell z * tilt d z = bell (d/2)*gate d z := by
    rw [normal,normal,tilt,gate,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf
  have h2 : bell (z-d) = bell z * tilt d z ^ 2 := by
    rw [normal,normal,tilt,pow_two (exp _),mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf
  rw [clash, mul_assoc d (bell (d/2)),← h1,h2,tangent]
  have hz := Resolution.bell_pos z
  field_simp

end Wits.Gaussian.Stage
