/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotWeight

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

def near (r x : ℝ) := if 0 ≤ r then Iio x else Ioi x
def hinge (r x : ℝ) := if 0 ≤ r then max (x-r) 0 else max (r-x) 0
theorem near_int (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun x => μ.real (near r x)) μ ∧
    (∫ x, μ.real (near r x) ∂μ) ≤ μ.real univ^2/2 := by
  obtain ⟨hi,hj,hh,hk⟩ := half_triangle μ
  by_cases h : 0 ≤ r
  · simpa [near,h] using And.intro hi hh
  simpa [near,h] using And.intro hj hk

theorem strip_weight (p : Parameters) (hc : OrdConnected s) (hr : r ∈ s) (hx : x ∈ s) :
    decay p x * (hinge r x * dens (aux p) x) ≤
    decay p r * ((aux p).source.restrict s).real (near r x) := by
  have ht : 0 ≤ decay p r * ((aux p).source.restrict s).real (near r x) :=
    mul_nonneg (decay_pos _ _).le measureReal_nonneg
  have hw := dens_nn (aux p) x
  have hp := (decay_pos p r).le
  by_cases he : 0 ≤ r
  · by_cases hy : r ≤ x
    · rw [near,if_pos he,measureReal_restrict_apply measurableSet_Iio,hinge,if_pos he,
        max_eq_left (sub_nonneg.mpr hy)]
      have hk := strip (aux p) (x := x) hy (fun y h => by
        rw [abs_of_nonneg (he.trans h.1.le),abs_of_nonneg (he.trans hy)];exact h.2.le)
      apply mul_le_mul (decay_antitone p (by rwa [abs_of_nonneg he,abs_of_nonneg (he.trans hy)]))
        _ (mul_nonneg (sub_nonneg.mpr hy) hw) hp
      exact hk.trans (measureReal_mono fun y h => ⟨h.2,hc.out hr hx ⟨h.1.le,h.2.le⟩⟩)
    rw [hinge,if_pos he,max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)),zero_mul,mul_zero]
    exact ht
  have hn := le_of_not_ge he
  by_cases hy : x ≤ r
  · rw [near,if_neg he,measureReal_restrict_apply measurableSet_Ioi,hinge,if_neg he,
      max_eq_left (sub_nonneg.mpr hy)]
    have hk := strip (aux p) (x := x) hy (fun y h => by
      rw [abs_of_nonpos (h.2.le.trans hn),abs_of_nonpos (hy.trans hn)];exact neg_le_neg h.1.le)
    apply mul_le_mul (decay_antitone p (by rw [abs_of_nonpos hn,abs_of_nonpos (hy.trans hn)]; exact neg_le_neg hy))
      _ (mul_nonneg (sub_nonneg.mpr hy) hw) hp
    exact hk.trans (measureReal_mono fun y h => ⟨h.1,hc.out hx hr ⟨h.1.le,h.2.le⟩⟩)
  rw [hinge,if_neg he,max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)),zero_mul,mul_zero]
  exact ht

theorem id_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source := by
  have hh : MemLp (fun x : ℝ => x) 2 p.source :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr p.source_moment.1
  exact hh.integrable (by norm_num)

theorem hinge_int (p : Parameters) (r : ℝ) : Integrable (hinge r) p.source := by
  have hm : Measurable (hinge r) := by
    unfold hinge
    by_cases h : 0 ≤ r <;> simp only [h,↓reduceIte] <;> fun_prop
  apply ((id_int p).sub (integrable_const r)).norm.mono' hm.aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.sub_apply,Real.norm_eq_abs,hinge]
  split <;> apply abs_le.mpr <;> constructor <;>
    first | exact (neg_nonpos.mpr (abs_nonneg _)).trans (le_max_right _ _) |
            apply max_le _ (abs_nonneg _); linarith [neg_le_abs (x-r),le_abs_self (x-r)]
end Knots

end Wits.Gaussian.V13
