/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Shape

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

def defect (H : Probe D) (M : Mesh a b n) (i : ℕ) (s : Bool) :=
  avg (fun z => D.w (M.atZ i z)*(H.corrected M i z*side s z))
theorem defect_cont (H : Probe D) (M : Mesh a b n) (hi : i < n) (s : Bool) :
    ContinuousOn (fun z => D.w (M.atZ i z)*(H.corrected M i z*side s z)) zone :=
  (pull M hi D.wc).mul ((H.corrected_cont M hi).mul (side_cont s).continuousOn)
namespace Zoom
variable (Z : D.Zoom M r x)
include Z
theorem defect_zero (s : Bool) :
    Tendsto (fun n => H.defect (M n) (r n) s) atTop (𝓝 0) := by
  have hh : avg (fun z => D.w x*(res 1 (H.bend x) z*side s z)) = 0 := by
    rw [avg,intervalIntegral.integral_const_mul,← avg,side_zero,mul_zero]
  rw [← hh]
  apply avg_limit (fun n => H.defect_cont (M n) (Z.index n) s)
    (continuousOn_const.mul ((show Continuous (res 1 (H.bend x)) by unfold res;fun_prop).continuousOn.mul
      (side_cont s).continuousOn))
  intro k hk z hz t _ ht
  have Y := Z.sub hk
  exact (Y.at_z D.wc hz).mul ((shape (H := H) Y hz ht).mul (((side_cont s).tendsto t).comp ht))

end Zoom

theorem defect_small (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, ∀ s, |H.defect (M n) i s| < c*D.margin (M n) i s := by
  apply all_cells hl hg
  intro k i x _ Z
  apply eventually_all.mpr
  intro s
  exact (Zoom.defect_zero (H := H) Z s).abs.eventually_lt ((Z.margin_limit s).const_mul c)
    (by rw [abs_zero];have := D.wp Z.base;positivity)

end Probe
end Wits.Gaussian.Spline.Off
