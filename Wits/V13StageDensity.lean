/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13StageFinite

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide TableBound Transfer Stage Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Central
variable {α δ l m q : ℝ} {f g : ℝ → ℝ} {n : ℕ} {G : Set ℝ} {C : Finset ℝ}
def shrink (x : ℝ) := 7*x/8

theorem density (p : Parameters) (x : ℝ) :
    dens p x = p.maxDensity * exp (-(x^2)/(2*p.σ^2)) := by
  simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero,maxDensity]; rfl

theorem positive (p : Parameters) (x : ℝ) : 0 < dens p x := by
  have := p.hs
  rw [density,maxDensity]
  positivity

theorem density_diff (p : Parameters) (x : ℝ) :
    HasDerivAt (dens p) (-(x/p.σ^2*dens p x)) x := by
  have := p.hs
  simp_rw [show dens p = fun z => p.maxDensity*exp (-(z^2)/(2*p.σ^2)) by funext;apply density]
  convert ((((hasDerivAt_id' x).pow 2).neg.div_const (2*p.σ^2)).exp.const_mul p.maxDensity) using 1
  try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  field_simp
  ring

theorem ratio (p : Parameters) (x y : ℝ) :
    dens p x = dens p y * exp ((y^2-x^2)/(2*p.σ^2)) := by
  rw [density,density,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem absorb_x (p : Parameters) (x : ℝ) :
    x*dens p x ≤ 4*p.σ*dens p (shrink x) := by
  have hs := p.hs
  have hh : x ≤ 4*p.σ*exp ((x^2-(shrink x)^2)/(2*p.σ^2)) := by
    have h : x ≤ 4*p.σ*((x^2-(shrink x)^2)/(2*p.σ^2)+1) := by
      unfold shrink
      rw [mul_add,mul_one,← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ hs
      nlinarith [sq_nonneg (x*p.σ-2*p.σ^2),sq_nonneg (x*p.σ),sq_nonneg (p.σ^2)]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [ratio p (shrink x) x]
  exact (mul_le_mul_of_nonneg_right hh (dens_nn p _)).trans_eq (by ring)

theorem exp_drop (_hq : 0 ≤ q) : q ≤ (1+q)*(1-exp (-q)) := by
  rw [Real.exp_neg,show (1+q)*(1-(exp q)⁻¹) = 1+q-(1+q)/exp q by rw [div_eq_mul_inv];ring]
  linarith only [(div_le_one (Real.exp_pos q)).mpr (by linarith [Real.add_one_le_exp q] :
    1+q ≤ exp q)]
end Wits.Gaussian.V13.Expansion
