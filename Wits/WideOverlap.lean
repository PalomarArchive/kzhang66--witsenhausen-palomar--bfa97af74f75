/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideUpper
public import Wits.Asymptotics

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def common (a b y : ℝ) := min (gaussianPDFReal a 1 y) (gaussianPDFReal b 1 y)
theorem common_int (a b : ℝ) : Integrable (common a b) := by
  apply (integrable_gaussianPDFReal a 1).mono'
  · apply Continuous.aestronglyMeasurable
    unfold common gaussianPDFReal
    fun_prop
  filter_upwards with y
  rw [Real.norm_eq_abs,common,abs_of_nonneg (le_min (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _))]
  exact min_le_left _ _

theorem compare_pdf {u v : ℝ} (hl : (u-y)^2 ≤ (v-y)^2) :
    gaussianPDFReal v 1 y ≤ gaussianPDFReal u 1 y := by
  rw [normalize,normalize,W,W]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) norm_pos.le

theorem common_eq (hab : a ≤ b) :
    (∫ y, common a b y) = 2*TableBound.Q ((b-a)/2) := by
  let m := (a+b)/2
  have hu : (∫ y in Ici m, common a b y) = TableBound.Q ((b-a)/2) := by
    rw [show (b-a)/2 = m-a by unfold m;ring,← (Resolution.tail_integral m a).2]
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    apply min_eq_left
    apply compare_pdf
    have h := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (show m ≤ y from hy))
    unfold m at h;linarith
  have hl : (∫ y in (Ici m)ᶜ, common a b y) =
      ∫ y in (Ici m)ᶜ, gaussianPDFReal b 1 y := by
    apply setIntegral_congr_fun measurableSet_Ici.compl
    intro y hy
    apply min_eq_right
    apply compare_pdf
    have h := mul_nonneg (sub_nonneg.mpr hab)
      (sub_nonneg.mpr (show y ≤ m from (lt_of_not_ge (show ¬m ≤ y from hy)).le))
    unfold m at h;linarith
  have hh := integral_add_compl (s := Ici m) measurableSet_Ici (integrable_gaussianPDFReal b 1)
  rw [(Resolution.tail_integral m b).2,integral_gaussianPDFReal_eq_one b one_ne_zero,
    show m-b = -((b-a)/2) by unfold m;ring,Q_neg] at hh
  rw [← integral_add_compl (s := Ici m) measurableSet_Ici (common_int a b),hu,hl]
  linarith
end Wits.Gaussian.Wide
