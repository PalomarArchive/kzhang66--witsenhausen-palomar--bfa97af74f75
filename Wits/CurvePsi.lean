/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveModel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

def grad (h : ℝ → ℝ) (y v : ℝ) := (1+(v-h y)*(y-v))*gaussianPDFReal v 1 y
def hess (h : ℝ → ℝ) (y v : ℝ) :=
  (2*(y-v)-(v-h y)+(v-h y)*(y-v)^2)*gaussianPDFReal v 1 y
def jerk (h : ℝ → ℝ) (y v : ℝ) :=
  (-3+3*(y-v)^2-3*(v-h y)*(y-v)+(v-h y)*(y-v)^3)*gaussianPDFReal v 1 y

theorem kernel_derivative (y v : ℝ) :
    HasDerivAt (fun t => gaussianPDFReal t 1 y) ((y-v)*gaussianPDFReal v 1 y) v := by
  have e : (fun t => gaussianPDFReal t 1 y) = fun t => unitFactor*W t y := by
    ext x;rw [normalize,W,W,sub_sq_comm]
  change HasDerivAt (fun t => gaussianPDFReal t 1 y)
    ((y-v)*(fun t => gaussianPDFReal t 1 y) v) v
  rw [e]
  convert (WD v y).const_mul unitFactor using 1
  ring
theorem grad_deriv (h : ℝ → ℝ) (y v : ℝ) : HasDerivAt (grad h y) (hess h y v) v := by
  have hd := (hasDerivAt_id' v).const_sub y
  have hu := (hasDerivAt_id' v).sub_const (h y)
  unfold grad hess
  convert ((hu.mul hd).const_add 1).mul (kernel_derivative y v) using 1
  try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  ring
theorem hess_deriv (h : ℝ → ℝ) (y v : ℝ) : HasDerivAt (hess h y) (jerk h y v) v := by
  have hd := (hasDerivAt_id' v).const_sub y
  have hu := (hasDerivAt_id' v).sub_const (h y)
  unfold hess jerk
  convert (((hd.const_mul 2).sub hu).add (hu.mul (hd.pow 2))).mul (kernel_derivative y v) using 1
  try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  ring

theorem poly_three {X : ℝ} (hX : 1 ≤ X) (ha : |a| ≤ X) (hb : |b| ≤ X) :
    |1+a*b| ≤ 10*X^4 ∧ |2*b-a+a*b^2| ≤ 10*X^4 ∧
      |-3+3*b^2-3*a*b+a*b^3| ≤ 10*X^4 := by
  have hx := zero_le_one.trans hX
  have h1 : X ≤ X^4 := le_self_pow₀ hX (by decide)
  have h2 : X^2 ≤ X^4 := pow_le_pow_right₀ hX (by decide)
  have h3 : X^3 ≤ X^4 := pow_le_pow_right₀ hX (by decide)
  have hab := mul_le_mul ha hb (abs_nonneg _) hx
  have hab2 := mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity) hx
  have hab3 := mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hb 3) (by positivity) hx
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  refine ⟨(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩
  · rw [abs_mul,abs_one];linarith
  · have hi := abs_sub (2*b) a
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
    rw [abs_mul,abs_pow]
    linarith
  have hi := abs_sub (-3+3*b^2) (3*a*b)
  have hj := abs_add_le (-3) (3*b^2)
  simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)] at hi hj ⊢
  linarith

end Wits.Gaussian.Spline
