/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffSmooth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

namespace Zoom
variable (Z : H.Zoom M r x)
include Z
theorem line_limit (hc : ContinuousOn h (Icc a b)) (hz : ∀ n, X n ∈ zone)
    (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => (M n).line h ((M n).atZ (r n) (X n))) atTop (𝓝 (h x)) := by
  have ht' := ht.add_const (1/2:ℝ)
  have h₁ := ((ht'.const_sub 1).mul (Z.left hc)).add (ht'.mul (Z.right hc))
  rw [show (1-(z+1/2))*h x+(z+1/2)*h x = h x by ring] at h₁
  apply h₁.congr'
  filter_upwards with n
  have hh : X n+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hz n).1],by linarith [(hz n).2]⟩
  rw [(M n).z_eq,(M n).line_cell _ (Z.index n) hh]
  rfl

theorem prof_limit (s : Smooth a b f g h) (hz : ∀ n, X n ∈ zone)
    (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => H.profile (M n) f h ((M n).atZ (r n) (X n))) atTop
      (𝓝 (res 1 (h x/H.ρ x^2) z)) := by
  obtain ⟨e,he,hh⟩ := Z.max_gap s.cont
  let A := fun n => (M n).atZ (r n) (X n)
  let D := fun n => (M n).width (r n)
  let j := fun n => h x/2*(X n^2-1/4)
  have h₁ : Tendsto (fun n => (L n:ℝ)^2*(f (A n)-(M n).line f (A n)-D n^2*j n))
      atTop (𝓝 0) := by
    have ha := he.mul (Z.scale.pow 2)
    rw [zero_mul] at ha
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) _ ha
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left
      (s.estimate (Z.index n) (hz n) (h x) (hh n).1 (hh n).2) (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  have h₂ := (Z.scale.pow 2).mul (((ht.pow 2).sub_const (1/4:ℝ)).const_mul (h x/2))
  have h₃ := (h₁.add h₂).add (Z.line_limit (H.tilt_cont s.cont) hz ht)
  convert h₃ using 2
  · unfold profile A D j;ring
  · unfold tilt res
    ring
end Zoom
end Branch
end Wits.Gaussian.Spline.Off
