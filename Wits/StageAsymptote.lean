/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageScale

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

theorem unit_exact : unitFactor*Real.pi / coef = 1/6 := by
  unfold unitFactor coef
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < √(2*Real.pi) := by positivity
  generalize √(2*Real.pi) = t at *
  field_simp
  nlinarith
theorem mass_exact (ha : 0 < a) (hb : b^2 = span a c) :
    bell (b/2)*Real.pi / K a = exp (-c)/(6*a) := by
  have hh : -((b/2)^2)/2 = -(2*a^2)-log a-log coef + -c := by
    rw [div_pow,hb,span]
    ring
  rw [normal,hh,Real.exp_add,Real.exp_sub,Real.exp_sub,Real.exp_log ha,Real.exp_log coef_pos]
  calc
    _ = unitFactor*Real.pi / coef * (exp (-c)/a) := by
      unfold K
      have := coef_pos
      field_simp
    _ = _ := by rw [unit_exact];ring

theorem principal_limit (c : ℝ) : Tendsto (fun a =>
    width a c*bell (width a c/2)*Real.pi / K a) atTop (𝓝 (2/3*exp (-c))) := by
  have ht := ((width_ratio c).mul_const (exp (-c))).div_const 6
  rw [show 4*exp (-c)/6 = 2/3*exp (-c) by ring] at ht
  apply ht.congr'
  filter_upwards [wide_enough c] with a h
  rw [mul_assoc, mul_div_assoc (width a c) (bell _ * Real.pi), mass_exact h.1 h.2.2.2.2]
  ring

def remotePrice (a : ℝ) := exp (-a)*(40*unitFactor*a+4)
theorem remote_zero : Tendsto remotePrice atTop (𝓝 0) := by
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (40*unitFactor)
  have hh := he.add ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 4)
  simp only [mul_zero,add_zero,Function.comp_def,pow_one] at hh
  apply hh.congr
  intro x
  unfold remotePrice
  ring

theorem remote_bound (ha : 1 ≤ a) (hb : 3*a < b) (hb' : b < 5*a) :
    decodeLoss b / K a ≤ remotePrice a := by
  have hp : 0 < b/2 := by linarith
  have hq := decay hp
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hq
  have hu := norm_pos
  have hi : K (b/2) ≤ K a*exp (-a) := by
    rw [K,K,← Real.exp_add,Real.exp_le_exp]
    nlinarith
  rw [div_le_iff₀ (show 0 < K a from Real.exp_pos _),mul_comm _ (K a),remotePrice,← mul_assoc]
  apply hq.trans
  exact mul_le_mul hi (by nlinarith) (by positivity)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

end Wits.Gaussian.Stage
