/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionFree

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {N : ℕ}
theorem eq_finite (p : Parameters) (hN : 1 ≤ N) :
    2*bell 1/(3*(1+(13+144*p.σ^2)/p.k^2))*(p.k^2*p.σ^2/(N:ℝ)^2) ≤
      p.JN N-p.optimum ∧ p.JN N-p.optimum < 96*p.k^2*p.σ^2/(N:ℝ)^2 :=
  ⟨eq_finite_lower p hN,eq_finite_upper p hN⟩

theorem finite_certificate (p : Parameters) (hk : p.k = 1/5) (hs : p.σ = 5)
    (hN : 1 ≤ N) {B : ℝ} (hb : B ≤ p.JN N) : B-96/(N:ℝ)^2 < p.optimum := by
  have he := eq_finite_upper p hN
  rw [hk,hs] at he
  norm_num at he
  linarith

def low (p : Parameters) :=
  Real.exp (-3/2)*p.k^2*p.σ^2/(36*64*(1+(13+196*p.σ^2)/p.k^2))
def high (p : Parameters) := 16*p.k^2*p.σ^2
def lossEq (p : Parameters) (N : ℕ) := equalBest p N-p.optimum
theorem low_pos (p : Parameters) : 0 < low p := by
  have := p.hs;have := p.Kpos;unfold low;positivity
theorem high_pos (p : Parameters) : 0 < high p := by
  have := p.hs;have := p.Kpos;unfold high;positivity
theorem rate_bounds (p : Parameters) (hN : 2 ≤ N) (hl : 1 ≤ Real.log N) :
    low p/(N*(Real.log N)^2) ≤ lossEq p N ∧
      lossEq p N ≤ high p*(Real.log N)^2/N := by
  have hp : (0:ℝ) < N := by positivity
  have hs := p.hs
  have hk := p.Kpos
  have ht : 0 < Real.log N := by linarith
  have he : (edge N)^2 = 2*Real.log N := Real.sq_sqrt (by positivity)
  have hb : 0 < edge N := (edge_rules hN).1
  have hb1 : 1 ≤ edge N := by nlinarith
  have hb2 : edge N ≤ 2*Real.log N := by nlinarith
  constructor
  · obtain ⟨z,hz,hz',hq⟩ := quantile hN
    apply le_trans _ (lower_equal p hN hz hq)
    have h1 : (1+z)^2 ≤ 8*Real.log N := by nlinarith
    have h2 : 1+(13+196*p.σ^2*(1+z)^2)/p.k^2 ≤
        8*Real.log N*(1+(13+196*p.σ^2)/p.k^2) := by
      rw [mul_add,mul_one,←mul_div_assoc]
      apply add_le_add (by linarith)
      apply div_le_div_of_nonneg_right _ hk.le
      linarith only [hl,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 196*p.σ^2)]
    unfold low
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 36*(N:ℝ))) h2 (by positivity) (by positivity))
    apply le_of_eq;ring
  apply le_trans (upper_equal p hN)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  have h1 : (edge N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have h2 : edge N+1+(edge N)⁻¹ ≤ 4*(Real.log N)^2 := by nlinarith
  unfold high
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p.k^2*p.σ^2)]

end Wits.Gaussian.Resolution
