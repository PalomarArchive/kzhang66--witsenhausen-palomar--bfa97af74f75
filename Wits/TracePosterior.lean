/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TraceScalar

@[expose] public section
/- S4.5. Direct integration of the posterior numerator on either side
   of the switch. The signal need not be differentiable or bounded. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Wits.Gaussian.Trace
open Packet
set_option maxHeartbeats 1150000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : ℝ → ℝ} {A : Set ℝ}
    {u z w g : ℝ}

def prob (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) (u z : ℝ) :=
  Packet.P μ A S (u+z)/φ 0 z
def U (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) (u z : ℝ) :=
  prob μ A S u z*(u-H μ A S (u+z))
def F (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) (u z : ℝ) :=
  U μ A S u z/(1+prob μ A S u z)
def term (u z w v : ℝ) := (u-w-v)*W (u+z) v/W z 0

theorem term_formula (hs : Measurable S) (u z w : ℝ) :
    Integrable (fun x => term u z w (S x)) μ ∧
    (∫ x, term u z w (S x) ∂μ) =
      (u-w-post (μ.map S) (u+z))*Z (μ.map S) (u+z)/W z 0 := by
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have ht : Integrable (term u z w) (μ.map S) := by
    apply ((((Zint (μ.map S) (u+z)).const_mul (u-w)).sub
      (Mint (μ.map S) (u+z))).div_const (W z 0)).congr
    filter_upwards with v
    simp only [Pi.sub_apply,term,sub_mul]
  refine ⟨(integrable_map_measure ht.aestronglyMeasurable hs.aemeasurable).mp ht,?_⟩
  rw [← integral_map hs.aemeasurable ht.aestronglyMeasurable]
  unfold term
  rw [integral_div]
  simp_rw [sub_mul (u-w)]
  rw [integral_sub ((Zint _ _).const_mul _) (Mint _ _),integral_const_mul]
  unfold post
  have hz := (Zpos (μ.map S) (u+z)).ne'
  unfold Z M at *
  field_simp

theorem term_exp (u z w v : ℝ) :
    term u z w v = (u-w-v)*Real.exp (-(u-v)*z-(u-v)^2/2) := by
  rw [term,mul_div_assoc,W,W,← Real.exp_sub]
  congr 2
  ring

omit [IsProbabilityMeasure μ] in
theorem prob_formula (μ : Measure ℝ) (A : Set ℝ) (S : ℝ → ℝ) (u z : ℝ) :
    prob μ A S u z = mass μ A*Z (kept μ A S) (u+z)/W z 0 := by
  rw [prob,Packet.P,φ,density_eq,normalize]
  have h := norm_pos.ne'
  have h' := (Wpos z 0).ne'
  field_simp

theorem left_equation (ha : μ A ≠ 0) (hs : Measurable S) (u z w : ℝ) :
    mass μ A * (∫ x, term u z w (S x) ∂ProbabilityTheory.cond μ A) =
      U μ A S u z-prob μ A S u z*w := by
  letI := cond_isProbabilityMeasure ha
  rw [(term_formula hs u z w).2,U,prob_formula μ A S]
  unfold H kept
  ring

theorem decay (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0) (hs : Measurable S)
    (ht : ∀ᵐ x ∂ProbabilityTheory.cond μ A, g ≤ u-S x)
    (hg : 0 < g) {z₀ : ℝ} (hz : z ≤ z₀) :
    U μ A S u z₀ ≤ U μ A S u z*Real.exp (g*(z-z₀)) := by
  letI := cond_isProbabilityMeasure ha
  have hi := (term_formula (μ := ProbabilityTheory.cond μ A) hs u z 0).1
  have hj := (term_formula (μ := ProbabilityTheory.cond μ A) hs u z₀ 0).1
  have hc := left_equation ha hs u z 0
  have hd := left_equation ha hs u z₀ 0
  simp only [mul_zero,sub_zero] at hc hd
  rw [← hd,← hc,mul_assoc,← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (mass_pos ha hb).le
  apply integral_mono_ae hj (hi.mul_const _)
  filter_upwards [ht] with x hx
  rw [term_exp,term_exp,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ u-0-S x)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)])

theorem trace_point (hA : MeasurableSet A) (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0)
    (hs : Measurable S) (hr : ∀ᵐ x ∂ProbabilityTheory.cond μ Aᶜ, u ≤ S x)
    (hz : z < 0) (hf : 0 ≤ F μ A S u z) :
    barrier (F μ A S u z) (-z) ≤ max (u-post (μ.map S) (u+z)) 0 := by
  let b := F μ A S u z
  let w := barrier b (-z)
  by_cases hw : 0 < w
  · apply le_max_of_le_left
    letI := cond_isProbabilityMeasure ha
    letI := cond_isProbabilityMeasure hb
    letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
    have he : -b ≤ ∫ x, term u z w (S x) ∂ProbabilityTheory.cond μ Aᶜ := by
      have hh := (term_formula (μ := ProbabilityTheory.cond μ Aᶜ) hs u z w).1
      have hc := integral_mono_ae (integrable_const (-b)) hh (by
        filter_upwards [hr] with x hx
        have hv := barrier_trial (neg_pos.mpr hz) hf (sub_nonneg.mpr hx) hw
        rw [term_exp,show -(u-S x)*z-(u-S x)^2/2 = -(-z*(S x-u))-(S x-u)^2/2 by ring]
        change -b ≤ _
        change (S x-u+w)*_ ≤ b at hv
        linarith)
      simpa [Measure.real] using hc
    have hp : 0 < prob μ A S u z := div_pos (P_pos ha hb hs _) (phi_pos _ _)
    have heq : (1+prob μ A S u z)*b = U μ A S u z :=
      mul_div_cancel₀ _ (by positivity)
    have hle : b ≤ mass μ A * (∫ x, term u z w (S x) ∂ProbabilityTheory.cond μ A) := by
      rw [left_equation ha hs]
      have h : w ≤ b := barrier_le hf (neg_pos.mpr hz)
      linarith [mul_le_mul_of_nonneg_left h hp.le]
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
  · exact (not_lt.mp hw).trans (le_max_right _ _)

end Wits.Gaussian.Trace
