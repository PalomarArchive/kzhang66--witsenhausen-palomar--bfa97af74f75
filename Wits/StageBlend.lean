/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StagePhase

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)

def blend (d z : ℝ) := d*bell (z-d)/(bell z+bell (z-d))
def base (d t y : ℝ) := lattice d (t-1/2) y - d/2
def channel (d t y : ℝ) := base d t y + blend d (y-base d t y)

theorem blend_cont (d : ℝ) : Continuous (blend d) := by
  have h : Continuous bell := by unfold bell gaussianPDFReal; fun_prop
  exact (continuous_const.mul (h.comp (continuous_id.sub continuous_const))).div
    (h.add (h.comp (continuous_id.sub continuous_const)))
    (fun x => (add_pos (Resolution.bell_pos _) (Resolution.bell_pos _)).ne')

theorem blend_range (hd : 0 < d) (z : ℝ) : 0 ≤ blend d z ∧ blend d z ≤ d := by
  have h := Resolution.bell_pos z
  have h' := Resolution.bell_pos (z-d)
  unfold blend
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem blend_eq (d z : ℝ) :
    (blend d z)^2*bell z + (d-blend d z)^2*bell (z-d) = clash d z := by
  have h := Resolution.bell_pos z
  have h' := Resolution.bell_pos (z-d)
  unfold blend clash
  field_simp
  ring

theorem channel_meas (d t : ℝ) : Measurable (channel d t) := by
  have hb : Measurable (base d t) := (grid_fixed _ _).sub_const _
  exact hb.add ((blend_cont d).measurable.comp (measurable_id.sub hb))
theorem channel_dist (hd : 0 < d) (t y : ℝ) : |channel d t y-y| ≤ d := by
  have hh := abs_le.mp (half_width hd (t-1/2) y)
  have ht := blend_range hd (y-base d t y)
  unfold channel
  apply abs_le.mpr
  unfold base at *
  constructor <;>linarith
theorem channel_bound (hd : 0 < d) (t u z : ℝ) :
    (u-channel d t (u+z))^2 ≤ 2*z^2+2*d^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (channel_dist hd t (u+z)) 2
  rw [sq_abs] at h
  linarith only [h,sq_nonneg (channel d t (u+z)-u-2*z)]
theorem base_eq (hd : 0 < d) (t x z : ℝ) :
    base d t (lattice d t x+z) = lattice d t x + d*(⌊z/d⌋:ℝ) := by
  unfold base lattice
  rw [show (d*(↑⌊x/d+t⌋+(1:ℝ)/2-t)+z)/d + (t-1/2) = z/d + (⌊x/d+t⌋:ℝ) by
    field_simp;ring,Int.floor_add_intCast,Int.cast_add]
  ring

end Wits.Gaussian.Stage
