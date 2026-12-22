/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Local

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

def chord (u v z : ℝ) := u*side false z + v*side true z
theorem chord_cont (u v : ℝ) : Continuous (chord u v) :=
  (continuous_const.mul (side_cont false)).add (continuous_const.mul (side_cont true))
def localErr (H : Probe D) (M : Mesh a b n) (i : ℕ) (P : ℝ → ℝ) (z : ℝ) :=
  D.w (M.atZ i z) * (H.T (M.atZ i z) - P z)^2
def remainder (H : Probe D) (M : Mesh a b n) (i : ℕ) (z : ℝ) :=
  H.T (M.atZ i z) - H.separate M i z
theorem rem_cont (H : Probe D) (M : Mesh a b n) (hi : i < n) :
    ContinuousOn (H.remainder M i) zone :=
  (pull M hi H.cont).sub (chord_cont _ _).continuousOn

theorem local_orthogonal (H : Probe D) (M : Mesh a b n) (hi : i < n)
    (hd : 0 < determinant D M i) (u v : ℝ) :
    avg (fun z => D.w (M.atZ i z)*(H.remainder M i z * chord u v z)) = 0 := by
  have hm (s : Bool) := zone_ii ((pull M hi D.wc).fun_mul
    ((H.rem_cont M hi).fun_mul (side_cont s).continuousOn))
  have hh : u * avg (fun z => D.w (M.atZ i z)*(H.remainder M i z * side false z)) +
      v * avg (fun z => D.w (M.atZ i z)*(H.remainder M i z * side true z)) = 0 := by
    unfold remainder
    rw [H.local_normal M hi hd,H.local_normal M hi hd,mul_zero,mul_zero,add_zero]
  rw [avg,avg,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((hm false).const_mul _) ((hm true).const_mul _)] at hh
  rw [←hh,avg]
  apply intervalIntegral.integral_congr
  intro z _
  unfold chord
  ring

theorem local_minimum (H : Probe D) (M : Mesh a b n) (hi : i < n)
    (hd : 0 < determinant D M i) (u v : ℝ) :
    avg (H.localErr M i (H.separate M i)) ≤ avg (H.localErr M i (chord u v)) := by
  let g := chord (H.value M i false-u) (H.value M i true-v)
  have he (z : ℝ) : H.T (M.atZ i z) - chord u v z = H.remainder M i z + g z := by
    unfold g chord remainder separate
    ring
  have hw := pull M hi D.wc
  have hr := H.rem_cont M hi
  have hg : ContinuousOn g zone := (chord_cont _ _).continuousOn
  have h1 := zone_ii (hw.mul (hr.pow 2))
  have h2 := (zone_ii (hw.mul (hr.mul hg))).const_mul (2:ℝ)
  have h3 := zone_ii (hw.mul (hg.pow 2))
  have ho : avg (fun z => D.w (M.atZ i z)*(H.remainder M i z*g z)) = 0 :=
    H.local_orthogonal M hi hd _ _
  have hl : 0 ≤ avg (fun z => D.w (M.atZ i z)*g z^2) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro z hz
    exact mul_nonneg (D.wp (M.subset hi (M.z_mem hi hz))).le (sq_nonneg _)
  have hh : H.localErr M i (chord u v) = fun z =>
      (D.w (M.atZ i z)*(H.remainder M i z)^2 +
       2*(D.w (M.atZ i z)*(H.remainder M i z*g z))) + D.w (M.atZ i z)*g z^2 := by
    ext z
    unfold localErr
    rw [he]
    ring
  unfold avg at ho
  erw [hh,avg,avg,intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,ho,mul_zero,add_zero]
  exact le_add_of_nonneg_right hl
end Probe
end Wits.Gaussian.Spline.Off
