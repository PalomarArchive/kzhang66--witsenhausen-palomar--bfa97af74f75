/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Dpoly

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

def curvatureCeiling (p : Parameters) (q : ℝ) :=
  (2*p.k^2)⁻¹ * (majorCeiling q * (1+105))

theorem curvature_ceiling (p : Parameters) (hq : 0 ≤ q) :
    C2 p q ≤ curvatureCeiling p q := by
  have hi := Transfer.noise_int 8
  have hh := integral_mono (major3_int q)
    (((integrable_const (1:ℝ)).add hi).const_mul (majorCeiling q)) (major_ceiling hq)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2*p.k^2)⁻¹)
  refine hh.trans_eq ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hi,
    integral_const,probReal_univ,one_smul,Transfer.noise_eight]

theorem dens_upper (p : Parameters) : dens p 0 ≤ p.σ⁻¹ := by
  have h1 : 1 ≤ Real.sqrt (2*Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  rw [dens_formula]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,
    Real.exp_zero,mul_one]
  simpa only [one_div] using one_div_le_one_div_of_le p.hs (le_mul_of_one_le_left p.hs.le h1)

def jumpCeiling (p : Parameters) (q : ℝ) :=
  2*(2*(1+512/p.k^2) + (jumpScale p q)^2/2 + 4*jumpScale p q)

def budgetCeiling (p : Parameters) (q : ℝ) := 2*(4*jumpCeiling p q + 4 + 2*cap p q + 6)

theorem jump_ceiling (p : Parameters) (hq : 0 ≤ q) :
    jumpConstant p q ≤ jumpCeiling p q := by
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at ht
  have hh : 1/2 ≤ Real.log 2 := by linarith
  have hs := jumpScale_pos p hq
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/2) hh).trans_eq ?_
  unfold jumpCeiling
  ring

theorem budget_ceiling (p : Parameters) (hq : 0 ≤ q) :
    gate p q ≤ budgetCeiling p q := by
  unfold gate budgetCeiling
  linarith only [jump_ceiling p hq]

end Wits.Gaussian.V14
