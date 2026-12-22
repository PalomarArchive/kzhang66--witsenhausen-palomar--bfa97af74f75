/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndPrecision

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

def envelope (r M z : ℝ) := 3*r+2*|z|+M

theorem noise_abs (n : ℕ) : Integrable (fun z : ℝ => |z|^n) noise := by
  simpa only [abs_pow] using (Transfer.noise_int n).abs

theorem envelope_int (r M : ℝ) :
    Integrable (fun z => envelope r M z ^ 2) noise ∧
    Integrable (fun z => 2*envelope r M z + |z| *(envelope r M z)^2) noise := by
  let c := 3*r+M
  constructor
  · apply ((((noise_abs 2).const_mul 4).add ((noise_abs 1).const_mul (4*c))).add
      (integrable_const (c^2))).congr
    refine .of_forall fun z => ?_
    simp only [Pi.add_apply,c,envelope]
    ring
  apply ((((noise_abs 3).const_mul 4).add ((noise_abs 2).const_mul (4*c))).add
    (((noise_abs 1).const_mul (4+c^2)).add (integrable_const (2*c)))).congr
  refine .of_forall fun z => ?_
  simp only [Pi.add_apply,c,envelope]
  ring

theorem residual (hg : ∀ y, |A y| ≤ 2*|y|+M) (hu : |u| ≤ r) (z : ℝ) :
    |u-A (u+z)| ≤ envelope r M z := by
  unfold envelope
  linarith only [abs_sub u (A (u+z)),hg (u+z),hu,abs_add_le u z]

theorem envelope_risk (hg : ∀ y, |A y| ≤ 2*|y|+M) (hu : |u| ≤ r) :
    R A u ≤ ∫ z, (envelope r M z)^2 ∂noise := by
  apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) (envelope_int r M).1
  refine .of_forall fun z => ?_
  have hp := pow_le_pow_left₀ (abs_nonneg _) (residual hg hu z) 2
  rwa [sq_abs] at hp

theorem risk_differentiable (hM : 0 ≤ M) (hc : Continuous A)
    (hg : ∀ y, |A y| ≤ 2*|y|+M) (u : ℝ) : DifferentiableAt ℝ (R A) u := by
  exact (Cutoff.formula_risk hc (show 0 ≤ M/2 by positivity)
    (fun y => by linarith only [hg y]) u).differentiableAt

theorem envelope_slope (hM : 0 ≤ M) (hc : Continuous A)
    (hg : ∀ y, |A y| ≤ 2*|y|+M) (hu : |u| ≤ r) :
    |deriv (R A) u| ≤ ∫ z, 2*envelope r M z + |z| *(envelope r M z)^2 ∂noise := by
  have hG (y) : |A y| ≤ 2*|y|+2*(M/2) := by linarith only [hg y]
  rw [(Cutoff.formula_risk hc (show 0 ≤ M/2 by positivity) hG u).deriv]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (envelope_int r M).2
  refine .of_forall fun z => ?_
  have he := residual hg hu z
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (u-A (u+z)))]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

end Wits.Gaussian.V13.Design.Mesh
