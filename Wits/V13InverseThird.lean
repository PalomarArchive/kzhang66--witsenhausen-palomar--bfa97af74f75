/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSmall
public import Wits.V11ThirdRisk
public import Wits.V11ComplexRisk

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

def cubic (g : ℝ → ℝ) (v y : ℝ) :=
  6*(y-v)+6*(v-g y)*((y-v)^2-1)+(v-g y)^2*((y-v)^3-3*(y-v))
def U3 (q z : ℝ) := 3+q+2*|z|
def major3 (q z : ℝ) :=
  6*|z|+6*(z^2+1)*U3 q z+(|z|^3+3*|z|)*(U3 q z)^2
def C2 (p : Parameters) (q : ℝ) :=
  (2*p.k^2)⁻¹*(∫ z, major3 q z ∂noise)

theorem major3_int (q : ℝ) : Integrable (major3 q) noise := by
  have hi (i : ℕ) : Integrable (fun z => |z|^i) noise := by
    simpa only [abs_pow] using (Transfer.noise_int i).abs
  have hu (i : ℕ) : Integrable (fun z => |z|^i * U3 q z) noise := by
    apply (((hi i).mul_const (3+q)).add ((hi (i+1)).const_mul 2)).congr
    filter_upwards with z
    simp only [Pi.add_apply,U3,pow_succ];ring
  have hv (i : ℕ) : Integrable (fun z => |z|^i * (U3 q z)^2) noise := by
    apply (((hu i).mul_const (3+q)).add ((hu (i+1)).const_mul 2)).congr
    filter_upwards with z
    simp only [Pi.add_apply,U3,pow_succ];ring
  apply ((((hi 1).const_mul 6).add (((hu 2).add (hu 0)).const_mul 6)).add
    ((hv 3).add ((hv 1).const_mul 3))).congr
  filter_upwards with z
  simp only [major3,Pi.add_apply,sq_abs]
  ring

theorem cubic_integral (hc : Continuous g) (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q) (v : ℝ) :
    deriv (deriv (deriv (R g))) v = ∫ z, cubic g v (v+z) ∂noise := by
  have hm : Measurable (cubic g v) := by unfold cubic;fun_prop
  rw [(risk_third hc hq hg v).deriv,Transfer.shift v hm,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [normalize,show W y v = W v y by unfold W;rw [sub_sq_comm]]
  unfold cubic riskDDD
  ring

theorem cubic_bound (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q) (v z : ℝ) :
    |cubic g v (v+z)| ≤ (1+|v|)^2*major3 q z := by
  have hu : 0 ≤ U3 q z := by unfold U3; positivity
  have hv : |v-g (v+z)| ≤ (1+|v|)*U3 q z := by
    unfold U3
    linarith only [abs_sub v (g (v+z)),hg (v+z),abs_add_le v z,
      mul_nonneg (abs_nonneg v) hq,mul_nonneg (abs_nonneg v) (abs_nonneg z)]
  have ht : 1+|v| ≤ (1+|v|)^2 := by nlinarith [abs_nonneg v]
  have h1 : |z^2-1| ≤ z^2+1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg z]
  have h2 : |z^3-3*z| ≤ |z|^3+3*|z| := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  unfold cubic
  rw [add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul,abs_pow (v-g (v+z)),abs_of_pos (by norm_num : (0:ℝ) < 6)]
  unfold major3
  have hw := hv.trans (mul_le_mul_of_nonneg_right ht hu)
  linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ (1+|v|)^2 by linarith [abs_nonneg v]) (abs_nonneg z),
    mul_le_mul hw h1 (abs_nonneg _) (by positivity),
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2) h2 (abs_nonneg _) (by positivity)]
end Inverse

end Wits.Gaussian.V13
