/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackSplit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

def heat (P : Set ℝ) (c b x : ℝ) := ∫ z, W P c (x+b*z) ∂noise

theorem W_cont (P : Set ℝ) (c : ℝ) : Continuous (W P c) := by
  unfold W
  by_cases he : P.Nonempty
  · simp only [if_pos he]
    exact ((continuous_infDist_pt P).pow 2).min continuous_const
  simp only [if_neg he]
  exact continuous_const

theorem W_nn (hc : 0 ≤ c) (P : Set ℝ) (x : ℝ) : 0 ≤ W P c x := by
  unfold W
  split
  · exact le_min (sq_nonneg _) hc
  exact hc

theorem W_int {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {F : E → ℝ} (hm : Measurable F) (hc : 0 ≤ c) (P : Set ℝ) :
    Integrable (fun x => W P c (F x)) μ := by
  apply (integrable_const c).mono' ((W_cont P c).measurable.comp hm).aestronglyMeasurable
  filter_upwards with x
  simp only [Function.comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (W_nn hc _ _)]
  exact cap_upper _ _ _

theorem heat_zero (P : Set ℝ) (c x : ℝ) : heat P c 0 x = W P c x := by
  simp [heat]

theorem heat_nn (P : Set ℝ) (hc : 0 ≤ c) (x b : ℝ) : 0 ≤ heat P c b x :=
  integral_nonneg (fun _ => W_nn hc _ _)

theorem heat_le (P : Set ℝ) (hc : 0 ≤ c) (x b : ℝ) : heat P c b x ≤ c := by
  have hi : Integrable (fun z => W P c (x+b*z)) noise := W_int (by fun_prop) hc _
  simpa [heat] using integral_mono hi (integrable_const c) (fun z => cap_upper P (x+b*z) c)

theorem heat_cont (P : Set ℝ) (hc : 0 ≤ c) (b : ℝ) : Continuous (heat P c b) := by
  unfold heat
  apply continuous_of_dominated (bound := fun _ => c)
  · intro x
    exact ((W_cont P c).comp (show Continuous (fun z : ℝ => x+b*z) by fun_prop)).aestronglyMeasurable
  · intro x
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (W_nn hc _ _)]
    exact cap_upper _ _ _
  · exact integrable_const _
  · filter_upwards with z
    exact (W_cont P c).comp (show Continuous (fun x : ℝ => x+b*z) by fun_prop)

theorem heat_int (P : Set ℝ) (hc : 0 ≤ c) (b : ℝ) (hf : Measurable f) :
    Integrable (fun z => heat P c b (f z)) noise := by
  apply (integrable_const c).mono' ((heat_cont P hc b).measurable.comp hf).aestronglyMeasurable
  filter_upwards with z
  simp only [Function.comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (heat_nn _ hc _ _)]
  exact heat_le _ hc _ _
end Wits.Gaussian.V13.Fin.Pack
