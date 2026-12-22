/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2CellShape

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

theorem average_node (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, i+1 < L n →
      let u := H.value (M n) i true
      let v := H.value (M n) (i+1) false
      |(u+v)/2-u| < c/(L n:ℝ)^2 ∧ |(u+v)/2-v| < c/(L n:ℝ)^2 := by
  filter_upwards [neighbour_fit (H := H) hl hg hc] with n hn i hi hj
  have h := abs_lt.mp (hn i hi hj)
  dsimp only
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

theorem continuous_gap (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, ∀ z ∈ zone,
      |(L n:ℝ)^2*(H.separate (M n) i z-U n ((M n).atZ i z))| < c := by
  apply all_cells hl hg
  intro k i x _ Z
  apply all_zone
  intro j Y z hj hz ht
  have hh := (Zoom.residual (Z.sub hj) (U := fun n => U (k (j n))) (H := H) (fun n => hp _) hz ht).sub
    (Zoom.separate_residual (H := H) (Z.sub hj) hz ht)
  rw [sub_self] at hh
  filter_upwards [hh.abs.eventually_lt_const (by rwa [abs_zero] : |(0:ℝ)| < c)] with n hn
  simp only [Function.comp_apply,Pi.sub_apply,remainder] at hn
  rw [←mul_sub, sub_sub_sub_cancel_left] at hn
  exact hn
end Probe
end Wits.Gaussian.Spline.Off
