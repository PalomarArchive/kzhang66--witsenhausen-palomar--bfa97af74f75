/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14KernelDominance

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

theorem jet2_derivative (g : ℝ → ℝ) (y : ℝ) (z : ℂ) :
    HasDerivAt (fun w => jet2 g w y) (jet3 g z y) z := by
  have hk : HasDerivAt (fun w => complexW w y) (((y:ℂ)-z)*complexW z y) z := by
    unfold complexW
    convert (((((hasDerivAt_id' z).const_sub (y:ℂ)).fun_pow 2).fun_neg).div_const 2).cexp using 1
    try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
    ring
  have hu := (hasDerivAt_id' z).const_sub (y:ℂ)
  have hv := (hasDerivAt_id' z).sub_const (g y:ℂ)
  have h := (((((hu.const_mul 4).fun_mul hv).const_add 2).fun_add
    (((hu.fun_pow 2).sub_const 1).fun_mul (hv.fun_pow 2)))).fun_mul hk
  unfold jet2 jet3 secondFactor thirdFactor
  convert h using 1
  ring

theorem jet2_int (hc : Continuous g) (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q)
    (z : ℂ) : Integrable (jet2 g z) := by
  refine (diskMaj_int ‖z‖ q).mono' ?_ (.of_forall fun y => (jet_bounds hq hg le_rfl y).1)
  apply Continuous.aestronglyMeasurable
  unfold jet2 secondFactor complexW
  fun_prop

theorem jet2_entire (hc : Continuous g) (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q) :
    Differentiable ℂ (fun z => ∫ y, jet2 g z y) := by
  intro z
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := jet2 g) (F' := jet3 g) (x₀ := z)
    (Metric.ball_mem_nhds _ (show (0:ℝ)<1 by norm_num))
    (.of_forall fun w => (jet2_int hc hq hg w).aestronglyMeasurable)
    (jet2_int hc hq hg z)
    (by apply Continuous.aestronglyMeasurable;unfold jet3 thirdFactor complexW;fun_prop)
    (.of_forall fun y w hw => (jet_bounds hq hg
      (show ‖w‖ ≤ ‖z‖+1 by
        have h1 := norm_sub_norm_le w z
        rw [Metric.mem_ball,dist_eq_norm] at hw
        linarith) y).2)
    (diskMaj_int (‖z‖+1) q)
    (.of_forall fun y w _ => jet2_derivative g y w)
  exact h.2.differentiableAt

theorem jet2_real (g : ℝ → ℝ) (x y : ℝ) :
    jet2 g (x:ℂ) y = (riskDD g x y : ℂ) := by
  unfold jet2 secondFactor complexW riskDD W
  push_cast
  ring

def diskDerivative (p : Parameters) (g : ℝ → ℝ) (z : ℂ) :=
  1 + (unitFactor:ℂ) * (∫ y, jet2 g z y) / (2 * (p.k:ℂ)^2)

theorem disk_entire (p : Parameters) (hc : Continuous g) (hq : 0 ≤ q)
    (hg : ∀ y, |g y| ≤ 2*|y|+q) : Differentiable ℂ (diskDerivative p g) :=
  (differentiable_const _).add (((differentiable_const _).mul
    (jet2_entire hc hq hg)).div_const _)

theorem jet2_formula (hc : Continuous g) (hq : 0 ≤ q)
    (hg : ∀ y, |g y| ≤ 2*|y|+q) (x : ℝ) :
    (unitFactor:ℂ) * (∫ y, jet2 g (x:ℂ) y) = ((deriv (deriv (R g)) x : ℝ) : ℂ) := by
  simp_rw [jet2_real,integral_complex_ofReal,(risk_second hc hq hg x).deriv]
  push_cast
  rfl

end Wits.Gaussian.V14
