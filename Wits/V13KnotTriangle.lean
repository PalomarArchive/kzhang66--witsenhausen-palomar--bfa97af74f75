/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotGrowth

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

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem half_triangle :
    Integrable (fun x => μ.real (Iio x)) μ ∧ Integrable (fun x => μ.real (Ioi x)) μ ∧
    (∫ x, μ.real (Iio x) ∂μ) ≤ μ.real univ^2/2 ∧
    (∫ x, μ.real (Ioi x) ∂μ) ≤ μ.real univ^2/2 := by
  let S := {z : ℝ × ℝ | z.2 < z.1}
  let W := S.indicator (1 : ℝ × ℝ → ℝ)
  have hw : Integrable W (μ.prod μ) :=
    (integrable_const _).indicator (measurableSet_lt measurable_snd measurable_fst)
  have he (x : ℝ) : (∫ y, W (x,y) ∂μ) = μ.real (Iio x) := by
    have hh : (fun y => W (x,y)) = (Iio x).indicator (1 : ℝ → ℝ) := by
      ext y
      simp [S,W,Set.indicator]
    rw [hh,integral_indicator_one measurableSet_Iio]
  have he' (x : ℝ) : (∫ y, W (y,x) ∂μ) = μ.real (Ioi x) := by
    have hh : (fun y => W (y,x)) = (Ioi x).indicator (1 : ℝ → ℝ) := by
      ext y
      simp [S,W,Set.indicator]
    rw [hh,integral_indicator_one measurableSet_Ioi]
  have hl := hw.integral_prod_left
  have hr := hw.integral_prod_right
  have heq := (integral_prod W hw).symm.trans (integral_prod_symm W hw)
  simp_rw [he] at hl heq
  simp_rw [he'] at hr heq
  have hle : (∫ x, μ.real (Iio x)+μ.real (Ioi x) ∂μ) ≤ (∫ _x, μ.real univ ∂μ) := by
    apply integral_mono (hl.add hr) (integrable_const _)
    intro x
    have hh := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iio (a := x))
    rw [compl_Iio] at hh
    exact (add_le_add le_rfl (measureReal_mono Ioi_subset_Ici_self)).trans_eq hh
  rw [integral_add hl hr,integral_const, smul_eq_mul] at hle
  exact ⟨hl,hr,by linarith,by linarith⟩
end Knots

end Wits.Gaussian.V13
