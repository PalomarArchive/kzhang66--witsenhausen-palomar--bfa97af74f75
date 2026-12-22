/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurvePsi

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

theorem enlarge (hc : 0 ≤ c) {D : ℝ} (hB : c ≤ B) (he : D*c ≤ B) (y : ℝ) :
    D*majorant c y ≤ majorant B y := by
  have h1 := pow_le_pow_left₀ (le_max_right (|y|-B) 0)
    (max_le_max (sub_le_sub_left hB |y|) (le_refl 0)) 2
  unfold majorant
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity))
    (Real.exp_le_exp.mpr (by linarith only [h1])) (Real.exp_pos _).le
    (mul_nonneg (hc.trans hB) (by positivity))

theorem psi_all (hB : 1 ≤ B) (hr : ∀ y, |h y| ≤ 2*|y|+B) :
    ∃ C ≥ B, ∀ y v, |v| ≤ B → |grad h y v| ≤ majorant C y ∧
      |hess h y v| ≤ majorant C y ∧ |jerk h y v| ≤ majorant C y := by
  let D := 2*B+2
  let C := max B (10*D^4*unitFactor)
  have hc : B ≤ C := le_max_left _ _
  refine ⟨C,hc,?_⟩
  intro y v hv
  have h0 := zero_le_one.trans hB
  have hd : 1 ≤ D := by unfold D;linarith
  let X := D*(1+|y|)
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hd (le_add_of_nonneg_right (abs_nonneg _))
  have h1 : |v-h y| ≤ X := by
    unfold X D
    nlinarith [abs_sub v (h y),hr y,abs_nonneg y]
  have h2 : |y-v| ≤ X := by
    unfold X D
    nlinarith [abs_sub y v,abs_nonneg y]
  have hl : max (|y|-C) 0 ≤ |v-y| := by
    apply max_le _ (abs_nonneg _)
    rw [abs_sub_comm]
    linarith [abs_sub_abs_le_abs_sub y v]
  have he : W y v ≤ Real.exp (-(max (|y|-C) 0)^2/2) := by
    apply Real.exp_le_exp.mpr
    have hu := pow_le_pow_left₀ (le_max_right _ _) hl 2
    rw [sq_abs] at hu
    linarith only [hu]
  have hh (z : ℝ) (hz : |z| ≤ 10*X^4) : |z*gaussianPDFReal v 1 y| ≤ majorant C y := by
    rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg ..),normalize]
    apply (mul_le_mul_of_nonneg_right hz (mul_nonneg norm_pos.le (by unfold W;positivity))).trans
    rw [← mul_assoc,show 10*X^4*unitFactor = (10*D^4*unitFactor)*(1+|y|)^4 by unfold X;ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      he (by unfold W;positivity) (mul_nonneg (h0.trans hc) (by positivity))
  obtain ⟨ha,hb,hc'⟩ := poly_three hx h1 h2
  exact ⟨hh _ ha,hh _ hb,hh _ hc'⟩

end Wits.Gaussian.Spline
