/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideEquality

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}

def truncate (n : ℕ) (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := min (F q) (n*roof q)
theorem trim_test (hf : Continuous F) (hn : ∀ q, 0 ≤ F q)
    (hb : ∀ q, F q ≤ B) (n : ℕ) : Test (truncate n F) B where
  cont := hf.min (continuous_const.mul roof_test.cont)
  bound := (hn 0).trans (hb 0)
  nn q := le_min (hn q) (mul_nonneg (Nat.cast_nonneg _) (roof_test.nn _))
  le q := (min_le_left _ _).trans (hb q)
  off q hq := by rw [truncate,roof_test.off _ hq,mul_zero,min_eq_right (hn q)]

theorem trim_limit (hf : Continuous F) (hn : ∀ q, 0 ≤ F q) (hb : ∀ q, F q ≤ B) :
    Tendsto (fun n => ∫ q, truncate n F q ∂product) atTop (𝓝 (∫ q, F q ∂product)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (trim_test hf hn hb n).cont.aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg ((trim_test hf hn hb n).nn _)]
    exact (trim_test hf hn hb n).le q
  have ha : ∀ᵐ q ∂product, |q.2| < 2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const)).mpr
      (.of_forall fun _ => unif_inside)
  filter_upwards [ha] with q hq
  have hr : 0 < roof q := by
    have := pow_lt_pow_left₀ hq (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    exact lt_max_of_lt_left (by nlinarith [sq_abs q.2])
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hr).eventually
    (eventually_ge_atTop (F q))] with n h
  exact (min_eq_left h).symm

end Wits.Gaussian.Wide
