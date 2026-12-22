/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TraceRisk
public import Wits.V11InlineBarrier
public import Wits.V11Counterexample

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Wits.Gaussian.V13
open Packet Trace
set_option maxHeartbeats 1150000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : ℝ → ℝ} {A : Set ℝ}
    {u z w g : ℝ}
theorem posterior_sufficient (hA : MeasurableSet A) (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0)
    (hs : Measurable S) (hr : ∀ᵐ x ∂ProbabilityTheory.cond μ Aᶜ, u ≤ S x)
    (trial : ∀ e : ℝ, 0 ≤ e → (e+w)*Real.exp (-(-z*e)-e^2/2) ≤ U μ A S u z-prob μ A S u z*w) :
    w ≤ u-post (μ.map S) (u+z) := by
    let b := U μ A S u z-prob μ A S u z*w
    letI := cond_isProbabilityMeasure ha
    letI := cond_isProbabilityMeasure hb
    letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
    have he : -b ≤ ∫ x, term u z w (S x) ∂ProbabilityTheory.cond μ Aᶜ := by
      have hh := (term_formula (μ := ProbabilityTheory.cond μ Aᶜ) hs u z w).1
      have hc := integral_mono_ae (integrable_const (-b)) hh (by
        filter_upwards [hr] with x hx
        have hv := trial (S x-u) (sub_nonneg.mpr hx)
        rw [term_exp,show -(u-S x)*z-(u-S x)^2/2 = -(-z*(S x-u))-(S x-u)^2/2 by ring]
        change -b ≤ _
        change (S x-u+w)*_ ≤ b at hv
        linarith)
      simpa [Measure.real] using hc
    have hle : b ≤ mass μ A * (∫ x, term u z w (S x) ∂ProbabilityTheory.cond μ A) := by
      rw [left_equation ha hs]
    have hn : 0 < μ.real Aᶜ := ENNReal.toReal_pos hb (measure_ne_top _ _)
    have ht : 0 ≤ ∫ x, term u z w (S x) ∂μ := by
      rw [split_avg hA ha hb (term_formula hs u z w).1]
      have hl := mul_le_mul_of_nonneg_left hle hn.le
      rw [← mul_assoc,mass,mul_div_cancel₀ _ hn.ne'] at hl
      linarith [mul_le_mul_of_nonneg_left he hn.le]
    rw [(term_formula hs u z w).2] at ht
    rw [le_div_iff₀ (Wpos z 0),zero_mul] at ht
    have hv := nonneg_of_mul_nonneg_left ht (Zpos _ _)
    change w ≤ u-post (μ.map S) (u+z)
    linarith

theorem posterior_lower {p G : ℝ} (hp : 0 ≤ p) (hg : 0 < g) (hG : g ≤ G) :
    g*(p*G)/(g+p*G) ≤ p*G/(1+p) := by
  have hn := mul_nonneg hp (hg.le.trans hG)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG hp) hn]
end Wits.Gaussian.V13
