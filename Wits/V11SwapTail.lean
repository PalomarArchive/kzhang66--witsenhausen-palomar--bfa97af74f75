/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Budget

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

def cap (r z : ℝ) := max (-r) (min r z)
def rem (r z : ℝ) := z - cap r z
def growth (r z : ℝ) := 2 * (Real.exp ((rem r z)^2/2) - 1)
def tailSize (r : ℝ) := Real.sqrt (4*bell r / r^3)

theorem size_sq (hr : 0 < r) : tailSize r ^ 2 = 4*bell r / r^3 :=
  Real.sq_sqrt (by have := Resolution.bell_pos r; positivity)

theorem cap_le (hr : 0 ≤ r) (z : ℝ) : |cap r z| ≤ r :=
  clip_max hr ((),z)
theorem cap_lip (r x y : ℝ) : |cap r x - cap r y| ≤ |x-y| := by
  unfold cap
  simp only [max_def,min_def,abs_eq_max_neg]
  split_ifs <;> linarith

theorem rem_abs (hr : 0 ≤ r) (z : ℝ) : |rem r z| = max (|z|-r) 0 := clip_err hr ((),z)

theorem rem_sq (r z : ℝ) : (rem r z)^2 ≤ growth r z := by
  unfold growth
  linarith only [Real.add_one_le_exp ((rem r z)^2/2)]
theorem growth_nn (r z : ℝ) : 0 ≤ growth r z := (sq_nonneg _).trans (rem_sq _ _)
theorem growth_even (hr : 0 ≤ r) (z : ℝ) : growth r (-z) = growth r z := by
  have h : |rem r (-z)| = |rem r z| := by rw [rem_abs hr,rem_abs hr,abs_neg]
  rw [growth,growth,← sq_abs (rem r (-z)),h,sq_abs]

def plusTail (r z : ℝ) := (Ioi r).indicator
  (fun t => 2 * (unitFactor * Real.exp (r^2/2) * Real.exp (-r * t) - bell t)) z

theorem plusTail_int (hr : 0 < r) :
    Integrable (plusTail r) ∧ (∫ z, plusTail r z) ≤ 2*bell r / r^3 := by
  have ht := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) r).const_mul
    (unitFactor * Real.exp (r^2/2))
  have hb : IntegrableOn bell (Ioi r) := (integrable_gaussianPDFReal _ _).integrableOn
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr ((ht.sub hb).const_mul 2),?_⟩
  unfold plusTail
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_sub ht hb,
    integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hr),← integral_Ici_eq_integral_Ioi]
  have he : (∫ z in Ici r, bell z) = TableBound.Q r := by
    simpa [bell] using (Resolution.tail_integral r 0).2
  have he' : unitFactor * Real.exp (r^2/2) * (-Real.exp (-r * r) / -r) = bell r / r := by
    rw [neg_div_neg_eq,← mul_div_assoc,mul_assoc,← Real.exp_add,bell,normalize,W]
    congr 3
    ring
  rw [he,he']
  have hq := mul_le_mul_of_nonneg_right (Wide.mills_lower r) (pow_nonneg hr.le 4)
  have hl : bell r / r - TableBound.Q r ≤ bell r / r^3 := by
    rw [div_sub' hr.ne',div_le_div_iff₀ hr (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 1+r^2 by positivity)
    linarith only [hq,Resolution.bell_pos r,mul_nonneg hr.le (Resolution.bell_pos r).le]
  linarith only [hl,show 2*bell r/r^3=2*(bell r/r^3) by ring]

end Swap

end Wits.Gaussian.V11
