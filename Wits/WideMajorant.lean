/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideSeparate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}

def envelope (x : ℝ) := unitFactor*Real.exp 1 * Real.exp (-(1/4)*x^2)
def rectangle (B : ℝ) (q : ℝ × ℝ) :=
  envelope q.1*(Icc (-3:ℝ) 3).indicator (fun _ => B) q.2
def plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
theorem env_pos (x : ℝ) : 0 < envelope x :=
  mul_pos (mul_pos norm_pos (Real.exp_pos _)) (Real.exp_pos _)
theorem rectangle_int (B : ℝ) : Integrable (rectangle B) plane := by
  have he : Integrable envelope :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul _
  have hh : IntegrableOn (fun _ => B) (Icc (-3:ℝ) 3) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  exact he.mul_prod (hh.integrable_indicator measurableSet_Icc)
theorem env_bound (h : |x-y| ≤ 1) : bell x ≤ envelope y := by
  rw [bell_eq,Quad.shape,envelope,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [Real.exp_le_exp]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  nlinarith [sq_nonneg (2*x-y)]
end Wits.Gaussian.Wide
