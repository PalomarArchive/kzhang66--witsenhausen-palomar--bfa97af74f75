/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageIntegral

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
variable {f g : ℝ → ℝ}
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}
open Central

theorem height_zero (p : Parameters) : p.maxDensity = unitFactor/p.σ := by
  unfold maxDensity unitFactor
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq p.hs.le,mul_inv,div_eq_mul_inv]

theorem debit_limit (hg : Scale P A) (c : ℝ) :
    Tendsto (fun n => debit (P n) (width (A n) c) (1/A n^2)) atTop (𝓝 0) := by
  have hu := (width_ratio c).comp hg.large
  have hx := hg.large.inv_tendsto_atTop
  have hy := hg.fast.inv_tendsto_atTop
  have h1 := ((((hu.pow 3).mul hy).mul_const unitFactor).div_const 3)
  have h2 := ((hu.mul hx).add (hx.pow 4)).add (hx.pow 2)
  have ht := h1.add h2
  norm_num at ht
  apply ht.congr'
  filter_upwards [hg.large.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,Pi.inv_apply,debit,height_zero]
  have := (P n).hs
  field_simp

end Wits.Gaussian.Stage
