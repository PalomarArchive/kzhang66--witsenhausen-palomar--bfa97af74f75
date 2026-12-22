/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SwapEntropy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
variable {Y Z : Ω → ℝ}

def avg (μ : Measure Ω) (U : Ω → ℝ) (y : ℝ) (Y : Ω → ℝ) :=
  (∫ x, Y x * kern U y x ∂μ) / den μ U y

theorem positive (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) (y : ℝ) :
    0 < den μ U y := dp (by exact NeZero.ne _) hu y

theorem density_map (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) (y : ℝ) :
    density (μ.map U) y = den μ U y := by
  unfold density den kern
  rw [integral_map hu.aemeasurable (by apply Continuous.aestronglyMeasurable;unfold gaussianPDFReal;fun_prop)]

theorem first_map (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) (y : ℝ) :
    (∫ x, U x * kern U y x ∂μ) = post (μ.map U) y * den μ U y := by
  letI : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have he : (∫ x, U x * kern U y x ∂μ) = unitFactor * M (μ.map U) y := by
    rw [M,integral_map hu.aemeasurable (by apply Continuous.aestronglyMeasurable;unfold W;fun_prop),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [kern,normalize]
    ring
  rw [he,← density_map μ hu,density_eq,post,mul_left_comm,div_mul_cancel₀ _ (Zpos _ _).ne']

theorem avg_noise (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) (y : ℝ) :
    avg μ U y (fun x => y-U x) = y - post (μ.map U) y := by
  have hi : Integrable (fun x => U x * kern U y x) μ := by
    apply (((ki μ hu y).const_mul y).sub (iz μ hu y)).congr
    filter_upwards with x
    simp only [Pi.sub_apply,wt,noz]
    ring
  unfold avg
  simp_rw [sub_mul]
  rw [integral_sub ((ki μ hu y).const_mul y) hi,integral_const_mul,first_map μ hu]
  exact (div_eq_iff (positive μ hu y).ne').mpr (by rw [sub_mul];rfl)

theorem avg_mul (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U)
    (y : ℝ) (Y : Ω → ℝ) :
    avg μ U y Y * den μ U y = ∫ x, Y x * kern U y x ∂μ :=
  div_mul_cancel₀ _ (positive μ hu y).ne'

omit [IsProbabilityMeasure μ] in
theorem avg_sub (hi : Integrable (fun x => Y x * kern U y x) μ)
    (hj : Integrable (fun x => Z x * kern U y x) μ) :
    avg μ U y (fun x => Y x - Z x) = avg μ U y Y - avg μ U y Z := by
  unfold avg
  simp_rw [sub_mul]
  rw [integral_sub hi hj,sub_div]

theorem avg_square (hu : Measurable U) (hi : Integrable (fun x => Y x * kern U y x) μ)
    {f : Ω → ℝ} (hj : Integrable f μ) (he : ∀ x, Y x ^2 * kern U y x ≤ f x) :
    (avg μ U y Y)^2 * den μ U y ≤ ∫ x, f x ∂μ := by
  let m := avg μ U y Y
  have h (x) : 2*m*(Y x*kern U y x)-m^2*kern U y x ≤ f x := by
    linarith only [he x,mul_nonneg (sq_nonneg (m-Y x)) (kp U y x).le]
  have hl := integral_mono (μ := μ)
    (show Integrable (fun x => 2*m*(Y x*kern U y x)-m^2*kern U y x) μ from
      (hi.const_mul _).sub ((ki μ hu y).const_mul _)) hj h
  rw [integral_sub (hi.const_mul _) ((ki μ hu y).const_mul _),
    integral_const_mul,integral_const_mul,← avg_mul μ hu y Y] at hl
  unfold m at hl
  unfold den at *
  linarith
end Swap

end Wits.Gaussian.V11
