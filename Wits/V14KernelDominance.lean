/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14ComplexFactor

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

def expFloor (y : ℝ) := Real.exp (-(1/4:ℝ)*y^2)
def diskMaj (r q y : ℝ) := (78 * Real.exp (r^2)) * ((1+q+r+|y|)^5 * expFloor y)

theorem powers_int (a : ℝ) (n i : ℕ) :
    Integrable (fun y => |y|^i * (a+|y|)^n * expFloor y) := by
  induction n generalizing i with
  | zero =>
    have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
      (show (-1:ℝ)<(i:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) i])).abs
    simpa only [Real.rpow_natCast_mul,Real.rpow_natCast,abs_mul,abs_pow,expFloor,
      abs_of_pos (Real.exp_pos _),pow_zero,mul_one] using h
  | succ n ih =>
    apply (((ih i).const_mul a).add (ih (i+1))).congr
    filter_upwards with y
    simp only [pow_succ,Pi.add_apply]
    ring

theorem diskMaj_int (r q : ℝ) : Integrable (diskMaj r q) := by
  have hsimpa := 
    (powers_int (1+q+r) 5 0).const_mul (78 * Real.exp (r^2))

  simp only [diskMaj,pow_zero,one_mul] at hsimpa
  exact hsimpa
theorem kernel_disk (hz : ‖z‖ ≤ r) (y : ℝ) :
    ‖complexW z y‖ ≤ Real.exp (r^2) * expFloor y := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  rw [complexW_norm,W,expFloor,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (y-2*z.re),sq_nonneg r]

def jet2 (g : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  secondFactor ((y:ℂ)-z) (z-(g y:ℂ)) * complexW z y
def jet3 (g : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  thirdFactor ((y:ℂ)-z) (z-(g y:ℂ)) * complexW z y

theorem jet_bounds (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q) (hz : ‖z‖ ≤ r) (y : ℝ) :
    ‖jet2 g z y‖ ≤ diskMaj r q y ∧ ‖jet3 g z y‖ ≤ diskMaj r q y := by
  have hr := (norm_nonneg _).trans hz
  let L := 1+q+r+|y|
  have hL : 1 ≤ L := by unfold L;linarith [abs_nonneg y]
  have h1 : ‖(y:ℂ)-z‖ ≤ L := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold L;linarith
  have h2 : ‖z-(g y:ℂ)‖ ≤ 3*L := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold L;linarith [hg y,abs_nonneg y]
  obtain ⟨hw,hu⟩ := factor_bounds hL h1 h2
  have hh : 32*L^4 ≤ 78*L^5 := by
    linarith only [pow_le_pow_right₀ hL (by decide : 4 ≤ 5),show 0 ≤ L^4 by positivity]
  have he : diskMaj r q y = 78*L^5*(Real.exp (r^2) * expFloor y) := by
    unfold diskMaj L; ring
  rw [jet2,jet3,norm_mul,norm_mul,he]
  have hl := zero_le_one.trans hL
  exact ⟨mul_le_mul (hw.trans hh) (kernel_disk hz y) (norm_nonneg _) (by positivity),
    mul_le_mul hu (kernel_disk hz y) (norm_nonneg _) (by positivity)⟩

end Wits.Gaussian.V14
