/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainChange

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
variable {p : Parameters} {T : ℝ → ℝ}

def budget (p : Parameters) (v : ℝ) :=
  (2*p.k^2+18)*v^2 + (2*(5+2*p.σ)^2+8*p.k^2*p.σ^2)

def bound (p : Parameters) (v : ℝ) :=
  p.maxDensity*Real.exp 1 * (budget p v * Real.exp (-(1/(32*p.σ^2))*v^2))

theorem bound_int (p : Parameters) : Integrable (bound p) := by
  have hs := p.hs
  have hd : 0 < 1/(32*p.σ^2) := by positivity
  have he := integrable_exp_neg_mul_sq hd
  have hh : Integrable (fun v : ℝ => v^2 * Real.exp (-(1/(32*p.σ^2))*v^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hd
      (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  apply ((((hh.const_mul (2*p.k^2+18)).add
    (he.const_mul (2*(5+2*p.σ)^2+8*p.k^2*p.σ^2)))).const_mul (p.maxDensity*Real.exp 1)).congr
  refine .of_forall fun v => ?_
  simp only [Pi.add_apply,bound,budget]
  ring

theorem score_growth (ht : T ∈ p.canonical) (x v : ℝ) :
    row (p.k^2) (R (p.fit T)) x v - Remote.score p T (p.fit T) x ≤
      budget p v * Real.exp (x^2/(4*p.σ^2)) := by
  have hs := p.hs
  have h0 := (Remote.canonical_policy ht).recv
  have hr : R (p.fit T) v ≤ (2+(3*(|v|+1)+2*p.σ))^2 := by
    rw [← major_mean]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable _)
    refine .of_forall fun z => ?_
    have he := risk_envelope (by positivity) h0 v v z (by simp)
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at he
  let a := x^2/(4*p.σ^2)
  have he : 8*p.k^2*p.σ^2*a = 2*p.k^2*x^2 := by unfold a;field_simp;ring
  have hh : 8*p.k^2*p.σ^2 ≤ budget p v := by
    unfold budget; nlinarith [sq_nonneg (5+2*p.σ),
      mul_nonneg (sq_nonneg p.k) (sq_nonneg v),sq_nonneg v]
  have hu : budget p v + 2*p.k^2*x^2 ≤ budget p v*Real.exp a := by
    have ha : 0 ≤ a := by unfold a;positivity
    linarith only [he,mul_le_mul_of_nonneg_right hh ha,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (le_trans (by positivity) hh)]
  refine le_trans ?_ hu
  have h1 := nonnegative p T x
  unfold row budget
  linarith only [hr,h1,sq_nonneg (3*|v|-(5+2*p.σ)),sq_abs v,
    mul_nonneg (sq_nonneg p.k) (sq_nonneg (v+x)),mul_nonneg (sq_nonneg p.k) (sq_nonneg p.σ)]

theorem dominated (ht : T ∈ p.canonical) {x v : ℝ} (hv : |v| ≤ 2*|x|+2*p.σ) :
    ‖charge p T x v‖ ≤ bound p v := by
  have hs := p.hs
  have hx : v^2 ≤ 8*x^2+8*p.σ^2 := by
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hv 2,sq_nonneg (|x|-p.σ),sq_abs x,sq_abs v]
  have hd : dens p x = p.maxDensity*Real.exp (-x^2/(2*p.σ^2)) := by
    simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero,maxDensity]
    erw [NNReal.coe_mk]
  rw [Real.norm_eq_abs,abs_of_nonneg (charge_nn ht x v),charge]
  apply le_trans (mul_le_mul_of_nonneg_left (score_growth ht x v) (show 0 ≤ dens p x from gaussianPDFReal_nonneg ..))
  rw [hd,bound]
  have he : Real.exp (-x^2/(2*p.σ^2)) * Real.exp (x^2/(4*p.σ^2)) ≤
      Real.exp 1 * Real.exp (-(1/(32*p.σ^2))*v^2) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    rw [show -x^2/(2*p.σ^2)+x^2/(4*p.σ^2) = -8*x^2/(32*p.σ^2) by field_simp;ring,
      show 1 + -(1/(32*p.σ^2))*v^2 = (32*p.σ^2-v^2)/(32*p.σ^2) by field_simp;ring,
      div_le_div_iff_of_pos_right (by positivity)]
    linarith only [hx,sq_nonneg p.σ]
  have hb : 0 ≤ budget p v := by unfold budget; positivity
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg p.maxDensity_nn hb)]

end Wits.Gaussian.Gain
