/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteWidth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
theorem decode_exp (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = log (1/p.k)) :
    exp (-((width a/2)^2/2)) = p.k^2/(a^2)^2 := by
  have hh := log_floor ha2
  have hz : (width a/2)^2/2 = 2*a^2+(log (a^2)+log (a^2)) := by
    unfold width
    rw [div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ a^2+log (a^2) by linarith)]
    ring
  rw [hz,neg_add,Real.exp_add,Real.exp_neg (log (a^2)+_),Real.exp_add,Real.exp_log
    (show 0 < a^2 by positivity)]
  have hk : exp (-(2*a^2)) = p.k^2 := Wide.scale p.hk he
  rw [hk,div_eq_mul_inv,← sq]

theorem small_numeric (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    8*a/(a^2)^2 ≤ 0.75*tau a := by
  have hh := log_floor ha2
  have hv : 8 ≤ 0.75*log (a^2)*a := by
    nlinarith only [mul_le_mul_of_nonneg_right hh ha.le,(tau_info ha ha2).2.2]
  rw [show 8*a/(a^2)^2 = 8/a/a^2 by field_simp;,tau,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ ha).mpr hv) (sq_nonneg _)

theorem noise_price (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = log (1/p.k)) :
    decodeLoss (width a/2)/p.k^2 ≤ 8*a/(a^2)^2 := by
  have hp := p.hk
  have hz : 0 < width a/2 := by linarith [width_floor ha ha2]
  have h1 := Resolution.tail_half hz.le
  have h2 : (width a/2)*unitFactor+1/2 ≤ a := by
    linarith only [mul_le_mul_of_nonneg_left factor.le hz.le,width_roof ha2 ha,
      (tau_info ha ha2).2.2]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-((width a/2)^2/2))).le
  apply (div_le_iff₀ p.Kpos).mpr
  rw [decodeLoss,bell_eq,Quad.shape]
  calc
    _ ≤ 8*a*exp (-((width a/2)^2/2)) := by linarith only [h1,h3]
    _ = _ := by rw [decode_exp ha ha2 he];ring
end Wits.Gaussian.V13.Fin
