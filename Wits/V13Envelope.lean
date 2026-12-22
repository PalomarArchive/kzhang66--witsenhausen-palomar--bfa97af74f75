/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Threshold

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def minor (p : Parameters) (A : ℝ → ℝ) := bic (p.k^2) (R (p.fit A))
def defect (p : Parameters) (A : ℝ → ℝ) (v : ℝ) :=
  H (p.k^2) (R (p.fit A)) v-minor p A v
def gradient (p : Parameters) (B : ℝ → ℝ) (v : ℝ) := 2*p.k^2*state p B v

namespace Response
variable (h : Response p A B)
include h
theorem contact_at (x : ℝ) :
    minor p A (B x) = H (p.k^2) (R (p.fit A)) (B x) :=
  contact p.Kpos h.opt (h.opt x)

theorem envelope (v : ℝ) :
    minor p A v = line (p.k^2) (R (p.fit A)) (state p B v) v := by
  have hh := (jump_chord p.Kpos h.smooth h.best (state p B v) v (h.bracket v)).2
  rw [row_dual p.Kpos (h.opt _)] at hh
  unfold minor line
  unfold row H at hh
  linarith only [hh]

theorem support (v w : ℝ) : gradient p B v*(w-v) ≤ minor p A w-minor p A v := by
  have hh := (dual_chain p.Kpos h.opt (state p B v) w).1
  rw [h.envelope v,gradient,minor,line]
  unfold line at hh
  linarith only [hh]

theorem grad_cont : Continuous (gradient p B) :=
  continuous_const.mul h.state_cont

theorem derivative (v : ℝ) : HasDerivAt (minor p A) (gradient p B v) v := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Tendsto (gradient p B) (𝓝[≠] v) (𝓝 (gradient p B v)) :=
    h.grad_cont.continuousAt.continuousWithinAt
  have hd : Tendsto (fun _ : ℝ => gradient p B v) (𝓝[≠] v) (𝓝 (gradient p B v)) :=
    tendsto_const_nhds
  have h1 := hd.min hc
  have h2 := hd.max hc
  rw [min_self] at h1
  rw [max_self] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show w ≠ v from hw) with hl|hl
    · apply (min_le_right _ _).trans
      rw [le_div_iff_of_neg (sub_neg.mpr hl)]
      linarith only [h.support w v]
    exact (min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr hl)).mpr (h.support v w))
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show w ≠ v from hw) with hl|hl
  · exact ((div_le_iff_of_neg (sub_neg.mpr hl)).mpr (h.support v w)).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [div_le_iff₀ (sub_pos.mpr hl)]
  linarith only [h.support w v]

theorem envelope_cont : Continuous (minor p A) :=
  continuous_iff_continuousAt.mpr fun x => (h.derivative x).continuousAt

theorem defect_cont : Continuous (defect p A) := by
  have hi := h.smooth
  have he := h.envelope_cont
  unfold defect H
  fun_prop

theorem defect_nn (v : ℝ) : 0 ≤ defect p A v :=
  sub_nonneg.mpr (dual_chain p.Kpos h.opt 0 v).2

theorem split (x v : ℝ) :
    row (p.k^2) (R (p.fit A)) x v-row (p.k^2) (R (p.fit A)) x (B x) =
      defect p A v + 2*p.k^2*(∫ w in B x..v, state p B w-x) := by
  have hd (w : ℝ) : HasDerivAt (fun t => minor p A t - 2*p.k^2*x*t)
      (2*p.k^2*(state p B w-x)) w := by
    convert (h.derivative w).sub ((hasDerivAt_id' w).const_mul (2*p.k^2*x)) using 1
    unfold gradient
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hd w)
      (Continuous.intervalIntegrable (continuous_const.mul (h.state_cont.sub continuous_const)) _ _),
    h.contact_at]
  unfold row defect H
  ring
end Response
end Refit

end Wits.Gaussian.V13
