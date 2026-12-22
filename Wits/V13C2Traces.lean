/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Minimum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

namespace Zoom
theorem change_limit (Z : D.Zoom M r x) (s : Bool) :
    Tendsto (fun n => H.change (M n) (r n) s) atTop (𝓝 0) := by
  have hh := (((defect_zero (H := H) Z s).mul (entry_limit Z (!s) (!s))).sub
    ((defect_zero (H := H) Z (!s)).mul (entry_limit Z s (!s)))).div
      (determinant_limit Z) (by have := D.wp Z.base;positivity)
  simp only [zero_mul,sub_zero,zero_div] at hh
  exact hh

theorem separate_residual (Z : D.Zoom M r x)
    (hz : ∀ n, X n ∈ zone) (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => (L n:ℝ)^2*(H.remainder (M n) (r n) (X n))) atTop (𝓝 (res 1 (H.bend x) z)) := by
  have hh := (shape (H := H) Z hz ht).sub
    (((change_limit (H := H) Z false).mul (((side_cont false).tendsto z).comp ht)).add
     ((change_limit (H := H) Z true).mul (((side_cont true).tendsto z).comp ht)))
  simp only [zero_mul,add_zero,sub_zero] at hh
  exact hh.congr' (.of_forall fun n => (H.deviation_eq _ _ _).symm)
end Zoom

theorem change_small (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, ∀ s, |H.change (M n) i s| < c := by
  apply all_cells hl hg
  intro k i x _ Z
  apply eventually_all.mpr
  intro s
  exact (Zoom.change_limit (H := H) Z s).abs.eventually_lt_const (by rw [abs_zero];exact hc)

theorem neighbour_fit (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, i+1 < L n →
      |H.value (M n) i true-H.value (M n) (i+1) false| < c/(L n:ℝ)^2 := by
  filter_upwards [change_small (H := H) hl hg (half_pos hc)] with n hn i hi hi'
  have hN := (M n).hn
  have hu := (abs_sub _ _).trans_lt (show |H.change (M n) i true|+|H.change (M n) (i+1) false| < c
    by linarith [hn i hi true,hn (i+1) hi' false])
  have he : H.value (M n) i true-H.value (M n) (i+1) false =
      (H.change (M n) i true-H.change (M n) (i+1) false)/(L n:ℝ)^2 := by
    simp only [value,Bool.false_eq_true,↓reduceIte]
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (L n:ℝ)^2)]
  exact div_lt_div_of_pos_right hu (by positivity)
end Probe
end Wits.Gaussian.Spline.Off
