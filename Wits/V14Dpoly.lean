/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Dmoments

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
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

def tailCeiling (p : Parameters) (q : ℝ) :=
  polyTail p q * (1+p.σ^18*34459425)

theorem tail_ceiling (p : Parameters) (hq : 0 ≤ q) :
    (∫ x, |x|^16*Pzero p q x ∂p.source) ≤ tailCeiling p q := by
  have hi : Integrable (fun x : ℝ => x^18) p.source := by
    simpa only [(by decide : Even 18).pow_abs] using moment p 18
  have hh := integral_mono (tail_moment p q)
    (((integrable_const (1:ℝ)).add hi).const_mul (polyTail p q)) (poly_tail p hq)
  refine hh.trans_eq ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hi,
    integral_const,probReal_univ,one_smul,source_eighteen,tailCeiling]

def majorCeiling (q : ℝ) := 6+12*(5+q)+4*(5+q)^2

theorem major_ceiling (hq : 0 ≤ q) (x : ℝ) :
    major3 q x ≤ majorCeiling q * (1+x^8) := by
  let s := max 1 |x|
  have hs : 1 ≤ s := le_max_left _ _
  have hs' := zero_le_one.trans hs
  have hx : |x| ≤ s := le_max_right _ _
  have hu : U3 q x ≤ (5+q)*s := by
    unfold U3
    linarith only [hx,hs,mul_le_mul_of_nonneg_left hs hq]
  have hu' : 0 ≤ U3 q x := by unfold U3;positivity
  have h2 : x^2+1 ≤ 2*s^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at ht
    linarith only [ht,one_le_pow₀ hs (n := 2)]
  have h3 : |x|^3+3*|x| ≤ 4*s^3 := by
    linarith only [pow_le_pow_left₀ (abs_nonneg x) hx 3,
      hx,pow_le_pow_right₀ hs (by decide : 1 ≤ 3),pow_one s]
  have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 6))
    hu hu' (by positivity)
  have h5 := mul_le_mul h3 (pow_le_pow_left₀ hu' hu 2) (sq_nonneg _) (by positivity)
  have h6 := max_power x 8
  rw [(by decide : Even 8).pow_abs] at h6
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h6
    (by unfold majorCeiling;positivity : 0 ≤ majorCeiling q))
  change major3 q x ≤ majorCeiling q * s^8
  unfold major3 majorCeiling
  linarith only [h4,h5,hx,pow_le_pow_right₀ hs (by decide : 1 ≤ 8),pow_one s,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 3 ≤ 8))
      (show 0 ≤ 5+q by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 5 ≤ 8)) (sq_nonneg (5+q))]

end Wits.Gaussian.V14
