/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveLocal
public import Wits.ObserveFar

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def decay (p : Parameters) :=
  p.maxDensity * (Real.exp (2*p.σ^2+2) * (Nat.factorial 15 : ℝ))
theorem decay_nn (p : Parameters) : 0 ≤ decay p :=
  mul_nonneg p.maxDensity_nn (by positivity)
theorem shell_density (p : Parameters) (n : ℕ) (x : ℝ) (hx : n ≤ |x|) :
    Central.dens p x * ((n:ℝ)+2)^15 ≤ decay p * (1/2:ℝ)^n := by
  have hs := p.hs
  have hx2 : (n:ℝ)^2 ≤ x^2 := by
    simpa using pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2
  have hd : -x^2/(2*p.σ^2) + (n+2:ℝ)+n ≤ 2*p.σ^2+2 := by
    rw [←le_sub_iff_add_le,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith [sq_nonneg ((n:ℝ)-2*p.σ^2)]
  have he : (2:ℝ)^n ≤ Real.exp n := by
    rw [←mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) n
  have hq := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (n:ℝ)+2) 15
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hq he (by positivity) (by positivity))
    (Real.exp_pos (-x^2/(2*p.σ^2))).le
  rw [←Real.exp_add,←Real.exp_add,←add_assoc] at h1
  have h2 := h1.trans (Real.exp_le_exp.mpr hd)
  rw [div_pow,one_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [show Central.dens p x = p.maxDensity*Real.exp (-x^2/(2*p.σ^2)) by
      simp only [Central.dens,gaussianPDFReal,NNReal.coe_mk,sub_zero,Parameters.maxDensity]; rfl,
    decay,mul_assoc,mul_assoc,mul_one]
  apply mul_le_mul_of_nonneg_left _ p.maxDensity_nn
  rw [←div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial 15:ℝ))]
  apply le_trans _ h2
  apply le_of_eq;ring

theorem shell_area (ht : T ∈ p.canonical) (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ x, Parameters.window T (n+1) ((n+2:ℝ)^5*t) x) ≤
      2*((n+2:ℝ)^5*t)*(H p*(n+2:ℝ)^5) := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  apply Parameters.window_area hm (by positivity) (by positivity)
  intro x hx
  have hq : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl : (n:ℝ)+2 ≤ (n+2:ℝ)^5 := le_self_pow₀ hq (by decide : 5 ≠ 0)
  have hi : (n+2:ℝ)^5*t ≤ (n+2:ℝ)^5 := mul_le_of_le_one_right (by positivity) ht1
  have he := le_mul_of_one_le_right p.hs.le (one_le_pow₀ hq (n := 5))
  unfold H
  linarith only [(Remote.canonical_policy ht).sig x,hx,hl,hi,he,p.hs]

end Wits.Gaussian.Observe
