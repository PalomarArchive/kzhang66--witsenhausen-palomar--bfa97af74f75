/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SwapTail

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
open TableBound

theorem growth_hi (hr : 0 < r) (hz : r < z) :
    growth r z * bell z = plusTail r z + plusTail r (-z) := by
  have ha : rem r z = z-r := by
    simp only [rem,cap,min_eq_left hz.le,max_eq_right (by linarith : -r ≤ r)]
  have hh : -z ∉ Ioi r := not_lt.mpr (by linarith : -z ≤ r)
  rw [plusTail,plusTail,indicator_of_mem (mem_Ioi.mpr hz),indicator_of_notMem hh,add_zero]
  have he : Real.exp ((rem r z)^2/2) * bell z =
      unitFactor * Real.exp (r^2/2) * Real.exp (-r*z) := by
    rw [ha,bell,normalize,W,mul_left_comm,← Real.exp_add]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  unfold growth
  linarith only [he]

theorem growth_split (hr : 0 < r) (z : ℝ) :
    growth r z * bell z = plusTail r z + plusTail r (-z) := by
  by_cases h : r < z
  · exact growth_hi hr h
  by_cases h' : r < -z
  · have he : bell (-z) = bell z := by
      rw [bell,bell,normalize,normalize,W,W]
      simp
    simpa only [growth_even hr.le,he,neg_neg,add_comm] using growth_hi hr h'
  have he : rem r z = 0 := by
    apply abs_eq_zero.mp
    rw [rem_abs hr.le,max_eq_right]
    exact sub_nonpos.mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  simp only [plusTail,indicator_of_notMem (show z ∉ Ioi r from h),
    indicator_of_notMem (show -z ∉ Ioi r from h'),growth,he]
  norm_num

theorem growth_int (hr : 0 < r) :
    Integrable (fun z => growth r z * bell z) ∧
    (∫ z, growth r z * bell z) ≤ tailSize r ^2 := by
  obtain ⟨hi,hg⟩ := plusTail_int hr
  have hj : Integrable (fun z => plusTail r (-z)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  simp_rw [growth_split hr]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_neg_eq_self _ volume,size_sq hr]
  linarith only [hg,show 4*bell r/r^3 = 2*(2*bell r/r^3) by ring]

def tail (r u y : ℝ) := growth r (y-u) * gaussianPDFReal u 1 y

theorem tail_row (hr : 0 < r) (u : ℝ) :
    Integrable (tail r u) ∧ (∫ y, tail r u y) ≤ tailSize r^2 := by
  have he : tail r u = fun y => growth r (y-u) * bell (y-u) := by
    funext y
    rw [tail,bell,normalize,normalize,W,W]
    congr 4
    ring
  obtain ⟨hi,hg⟩ := growth_int hr
  rw [he,integral_sub_right_eq_self (fun z => growth r z * bell z) u]
  exact ⟨((measurePreserving_sub_right (volume : Measure ℝ) u).integrable_comp
    hi.aestronglyMeasurable).mpr hi,hg⟩

theorem tail_bill (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) (hr : 0 < r) :
    Bill μ (fun x => tail r (U x)) (tailSize r^2) := by
  apply bill_of_rows (U := fun _ => tailSize r^2) (fun x y =>
      mul_nonneg (growth_nn _ _) (gaussianPDFReal_nonneg _ _ _)) _
    (fun x => (tail_row hr _).1) (fun x => (tail_row hr _).2) (integrable_const _) (by simp)
  simp only [Function.uncurry,tail,growth,rem,cap,gaussianPDFReal]
  fun_prop
end Swap

end Wits.Gaussian.V11
