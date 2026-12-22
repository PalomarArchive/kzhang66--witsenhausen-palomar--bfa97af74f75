/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageDirection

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
variable {f g : ℝ → ℝ}

def margin (t c α : ℝ) :=
  (1-4*α)*exp t*(4-α)*exp (-c)*exp (-(α^2)/2)*(1-α)*exp 1*(2-α)/8

theorem choose_margin (hc : c < 1+t) :
    ∃ α, 0 < α ∧ α < 1/16 ∧ 1 < margin t c α := by
  have h0 : 1 < margin t c 0 := by
    have he := Real.one_lt_exp_iff.mpr (show 0 < t+ -c+1 by linarith)
    rw [Real.exp_add,Real.exp_add] at he
    norm_num [margin]
    linarith
  have hf : Continuous (margin t c) := by unfold margin;fun_prop
  have hh : ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < α ∧ α < 1/16 ∧ 1 < margin t c α := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
      (hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.eventually
        (lt_mem_nhds h0)] with x hx hy hz
    exact ⟨hx,hy,hz⟩
  exact hh.exists

theorem in_shell (ha : 0 < a) (hl : 3*a < d)
    (hl' : (4-η)*a < d) (hu : d < (4+η)*a) (hm : α ≤ a) (hm' : α ≤ η*a) :
    inside a η d α := by
  intro z hz
  have hz₁ : 0 < z := by linarith [hz.1]
  have hz₂ : z-d ≤ 0 := by linarith [hz.2]
  refine ⟨hz₁,hz₂,?_,?_⟩
  · change ¬ η < |(|z|/(2*a)-1)|
    rw [abs_of_pos hz₁,not_lt,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
      le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;>linarith [hz.1,hz.2]
  change ¬ η < |(|z-d|/(2*a)-1)|
  rw [abs_of_nonpos hz₂,not_lt,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;>linarith [hz.1,hz.2]

theorem near_range (c : ℝ) (hη : 0 < η) (hα : 0 < α) :
    ∀ᶠ a : ℝ in atTop, ∀ d, spacing a*a < d → d < width a c →
      inside a η d α ∧ (4-α)*a ≤ d ∧ (1-α)*width a c ≤ d ∧ (1-α)*Real.pi ≤ area d α := by
  have h1 := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3)
  have hh := (area_limit hα).eventually (le_mem_nhds (by nlinarith [Real.pi_pos] :
    (1-α)*Real.pi < Real.pi))
  have h2 := (width_ratio c).const_mul (1-α)
  have h3 := h2.eventually_lt spacing_limit (by linarith)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop α,
    (tendsto_id.const_mul_atTop hη).eventually (eventually_ge_atTop α),
    h1.eventually (eventually_forall_ge_atTop.mpr hh),
    spacing_limit.eventually (lt_mem_nhds (by linarith : 4-α < 4)),
    spacing_limit.eventually (lt_mem_nhds (by linarith : 4-η < 4)),
    spacing_limit.eventually (lt_mem_nhds (by norm_num : (3:ℝ)<4)),
    (width_ratio c).eventually (gt_mem_nhds (by linarith : (4:ℝ)<4+η)),h3]
    with a ha h4 h5 h6 h7 h8 h9 h10 h11
  intro d hd hu
  have h12 := (mul_lt_mul_of_pos_right h9 ha).trans hd
  rw [← mul_div_assoc,div_lt_iff₀ ha] at h11
  exact ⟨in_shell ha h12 ((mul_lt_mul_of_pos_right h8 ha).trans hd)
    (hu.trans ((div_lt_iff₀ ha).mp h10)) h4 h5,
    ((mul_lt_mul_of_pos_right h7 ha).trans hd).le,(h11.trans hd).le,h6 d h12.le⟩

end Wits.Gaussian.Stage
