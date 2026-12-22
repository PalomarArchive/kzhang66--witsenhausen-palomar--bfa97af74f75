/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageUpper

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

def coef := 3*√(2*Real.pi)
def span (a h : ℝ) := 16*a^2+8*log a+8*log coef+8*h
def width (a h : ℝ) := √(span a h)
def baseline (p : Parameters) :=
  (16*log (1/p.k)+4*log (log (1/p.k))+8*log (3*√(2*Real.pi)))/12

theorem coef_pos : 0 < coef := by unfold coef; positivity
theorem span_ratio (c : ℝ) : Tendsto (fun a => span a c/a^2) atTop (𝓝 16) := by
  have h := (((tendsto_const_nhds (x := (16:ℝ))).add
    ((small_log.div_atTop tendsto_id).const_mul 8)).add
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop (8*log coef))).add
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop (8*c))
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  simp only [id_eq,span]
  field_simp

theorem width_ratio (c : ℝ) : Tendsto (fun a => width a c/a) atTop (𝓝 4) := by
  have h := (span_ratio c).sqrt
  rw [show √(16:ℝ) = 4 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq ha.le,width]
theorem wide_enough (c : ℝ) :
    ∀ᶠ a in atTop, 0 < a ∧ 3*a < width a c ∧ width a c < 5*a ∧
      0 < width a c ∧ width a c ^ 2 = span a c := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (width_ratio c).eventually (lt_mem_nhds (by norm_num : (3:ℝ)<4)),
    (width_ratio c).eventually (gt_mem_nhds (by norm_num : (4:ℝ)<5))] with a ha h1 h2
  have h3 := (lt_div_iff₀ ha).mp h1
  have h4 : 0 < width a c := by linarith
  exact ⟨ha,h3,(div_lt_iff₀ ha).mp h2,h4,Real.sq_sqrt (Real.sqrt_pos.mp h4).le⟩
theorem width_grows (c : ℝ) : Tendsto (fun a => width a c) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3))
  exact (wide_enough c).mono (fun a ha => ha.2.1.le)
theorem baseline_eq (hs : a^2 = log (1/p.k)) :
    baseline p = span a 0 / 12 := by
  rw [baseline,← hs,Real.log_pow]
  unfold span coef
  push_cast
  ring

end Wits.Gaussian.Stage
