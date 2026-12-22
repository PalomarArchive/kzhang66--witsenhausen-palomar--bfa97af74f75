/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11RationalTests

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem probe_distinguishes (ht : T ∈ p.canonical) (hu : U ∈ p.canonical) (hl : T x < U x)
    (he : ∀ A, RatStep A → coord p A T = coord p A U) : False := by
  obtain ⟨q,r,hqr,hsub⟩ := separated ht hu hl
  let f := probe q r
  let w := fun y => ((T y-f y)^2+(U y-0)^2)-((U y-f y)^2+(T y-0)^2)
  have hpos (y) (hy : y ∈ Ioo (q:ℝ) (r:ℝ)) : 0 < w y := by
    unfold w f
    rw [probe_eval,if_pos hy]
    linarith [hsub _ hy]
  have hn : 0 ≤ w := by
    intro y
    change 0 ≤ w y
    by_cases hy : y ∈ Ioo (q:ℝ) (r:ℝ)
    · exact (hpos _ hy).le
    · unfold w f
      rw [probe_eval,if_neg hy]
      linarith
  have ha := (probe_step q r).signal p
  have hz := zero_test.signal p
  have i1 := first_int (signal_sq ht.1) ha
  have i2 := first_int (signal_sq hu.1) hz
  have i3 := first_int (signal_sq hu.1) ha
  have i4 := first_int (signal_sq ht.1) hz
  have hw : Integrable w p.source := (i1.add i2).sub (i3.add i4)
  have h0 : 0 < p.source (Ioo (q:ℝ) (r:ℝ)) := by
    apply pos_iff_ne_zero.mpr
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    exact not_le_of_gt (sub_pos.mpr hqr) h'
  have h5 := (integral_pos_iff_support_of_nonneg hn hw).mpr
    (h0.trans_le (measure_mono (fun y hy => (hpos y hy).ne')))
  have h6 := he _ (probe_step q r)
  have h7 := he _ zero_test
  unfold coord firstSq at h6 h7
  unfold w f at h5
  have h8 := integral_sub (i1.add i2) (i3.add i4)
  simp only [Pi.add_apply] at h8
  rw [h8,integral_add i1 i2,integral_add i3 i4,h6,h7,sub_self] at h5
  exact lt_irrefl 0 h5

theorem canonical_equal (ht : T ∈ p.canonical) (hu : U ∈ p.canonical)
    (he : ∀ A, RatStep A → coord p A T = coord p A U) : T = U := by
  funext x
  exact le_antisymm (le_of_not_gt fun h => probe_distinguishes hu ht h fun A ha => (he A ha).symm)
    (le_of_not_gt fun h => probe_distinguishes ht hu h he)

end Wits.Gaussian.V11
