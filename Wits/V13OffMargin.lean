/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffGlobal
public import Wits.V13OffProfile

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

def defect (H : Branch p a b) (M : Mesh a b n) (i : ℕ) (s : Bool) :=
  avg (fun z => H.w (M.atZ i z)*(H.corrected M i z*side s z))
def margin (H : Branch p a b) (M : Mesh a b n) (i : ℕ) (s : Bool) :=
  avg (fun z => H.w (M.atZ i z)*difference s z)

theorem defect_cont (H : Branch p a b) (M : Mesh a b n) (hi : i < n) (s : Bool) :
    ContinuousOn (fun z => H.w (M.atZ i z)*(H.corrected M i z*side s z)) zone :=
  (pull M hi H.wc).mul ((H.corrected_cont M hi).mul (side_cont s).continuousOn)
theorem margin_cont (H : Branch p a b) (M : Mesh a b n) (hi : i < n) (s : Bool) :
    ContinuousOn (fun z => H.w (M.atZ i z)*difference s z) zone :=
  (pull M hi H.wc).mul (difference_cont s).continuousOn

namespace Zoom
variable (Z : H.Zoom M r x)
include Z
theorem defect_zero (s : Bool) :
    Tendsto (fun n => H.defect (M n) (r n) s) atTop (𝓝 0) := by
  have hh : avg (fun z => H.w x*(res 1 (H.bend x) z*side s z)) = 0 := by
    rw [avg,intervalIntegral.integral_const_mul,← avg,side_zero,mul_zero]
  rw [← hh]
  apply avg_limit (fun n => H.defect_cont (M n) (Z.index n) s)
    (continuousOn_const.mul ((show Continuous (res 1 (H.bend x)) by unfold res;fun_prop).continuousOn.mul
      (side_cont s).continuousOn))
  intro k hk z hz t _ ht
  have Y := Z.sub hk
  exact (Y.at_z H.wc hz).mul ((Y.shape hz ht).mul (((side_cont s).tendsto t).comp ht))

theorem margin_limit (s : Bool) :
    Tendsto (fun n => H.margin (M n) (r n) s) atTop (𝓝 (H.w x*(1/6))) := by
  have hh : avg (fun z => H.w x*difference s z) = H.w x*(1/6) := by
    rw [avg,intervalIntegral.integral_const_mul,← avg,difference_avg]
  rw [← hh]
  apply avg_limit (fun n => H.margin_cont (M n) (Z.index n) s)
    (continuousOn_const.mul (difference_cont s).continuousOn)
  intro k hk z hz t _ ht
  exact ((Z.sub hk).at_z H.wc hz).mul (((difference_cont s).tendsto t).comp ht)
end Zoom

theorem defect_small (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, ∀ s, |H.defect (M n) i s| < c*H.margin (M n) i s := by
  apply all_cells hl hg
  intro k i x _ Z
  apply eventually_all.mpr
  intro s
  exact (Z.defect_zero s).abs.eventually_lt ((Z.margin_limit s).const_mul c)
    (by rw [abs_zero];have := H.wp Z.base;positivity)
end Branch

end Wits.Gaussian.Spline.Off
