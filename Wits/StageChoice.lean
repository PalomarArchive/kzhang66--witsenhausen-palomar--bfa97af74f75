/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageIntegral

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
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}
open Central

def west (h : ℝ → ℝ) (a t η u : ℝ) := price a t * down h a η u
def east (h : ℝ → ℝ) (a t η u : ℝ) := price a t * up h a η u
def fair (h : ℝ → ℝ) (a t η b : ℝ) :=
  {u | riskFinite h u ∧ west h a t η u + east h a t η u < b^2/4}

theorem fair_bound (hb : 0 < b) (hw : b < 5*a) (hh : Measurable h)
    (hu : u ∈ fair h a t η b) :
    R h u ≤ (13/exp t)*K a*a^2 := by
  have hk : 0 < K a := Real.exp_pos _
  obtain ⟨he,_,_,hr⟩ := local_split hh hu.1 a η
  have h1 := hu.2
  rw [west,east,← mul_add,← he] at h1
  have h2 := (mul_le_mul_of_nonneg_left hr (price_pos a t).le).trans_lt h1
  have h3 : b^2 < 25*a^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (price_pos a t)
  have he' : price a t * (13/exp t*K a*a^2) = 13*a^2 := by
    unfold price
    field_simp
  rw [he']
  linarith [sq_nonneg a]

theorem placed (hη : 0 < η) (hc : c < 1+t) :
    ∃ α, ∀ᶠ a : ℝ in atTop, ∀ h : ℝ → ℝ, Measurable h →
      Layout (fair h a t η (width a c)) (west h a t η) (east h a t η)
        α (width a c) (1/a^2) := by
  obtain ⟨α,ha,ha',hm⟩ := choose_margin hc
  refine ⟨α,?_⟩
  filter_upwards [wide_enough c,near_range c hη ha,apart (13/exp t),eventually_gt_atTop (2:ℝ),
    spacing_limit.eventually (lt_mem_nhds (by norm_num : (3:ℝ)<4))]
    with a hw hs hr ha0 hs0
  intro h hh
  let b := width a c
  obtain ⟨hp,hb1,hb2,hb3,hb4⟩ := hw
  have hb5 := mul_lt_mul_of_pos_right hs0 hp
  have hu : ∀ u ∈ fair h a t η b, ∀ v ∈ fair h a t η b,
      1/a^2 ≤ |u-v| → spacing a*a < |u-v| := by
    intro u hu v hv hd
    exact (hr h hh u v hu.1 hv.1 (fair_bound hb3 hb2 hh hu)
      (fair_bound hb3 hb2 hh hv)).resolve_left (not_lt.mpr hd)
  have hf : ∀ u ∈ fair h a t η b,
      0 ≤ west h a t η u ∧ 0 ≤ east h a t η u ∧ west h a t η u + east h a t η u < b^2/4 := by
    intro u hu
    have hq := local_split hh hu.1 a η
    exact ⟨mul_nonneg (price_pos a t).le hq.2.1,mul_nonneg (price_pos a t).le hq.2.2.1,hu.2⟩
  refine ⟨ha,ha',hb3,by positivity,?_,hf,?_,?_⟩
  · linarith [(div_le_one (by positivity : 0 < a^2)).mpr (by nlinarith : 1 ≤ a^2)]
  · intro u hx v hy hd
    linarith [hu u hx v hy hd]
  intro u hx v hy hd
  have hpos : 0 < v-u := lt_of_lt_of_le (by positivity) hd
  have hd' := hu u hx v hy (by rw [abs_sub_comm,abs_of_pos hpos];exact hd)
  rw [abs_sub_comm,abs_of_pos hpos] at hd'
  have h0 := (hf u hx).2.1
  have h1 := (hf v hy).1
  rcases le_or_gt b (v-u) with hd1|hd1
  · have h2 := (side_bounds ha ha' hb3 h0).2
    have h3 := (side_bounds ha ha' hb3 h1).2
    unfold b at hd1
    linarith
  obtain ⟨hi,h2,h3,h4⟩ := hs (v-u) hd' hd1
  apply sided ha ha' hb3 h0 h1 h3
  apply (pressure hp hb4 hb3 hd1 h2 h3 h4 ha' hm).trans
  rw [east,west,← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (directional hh hx.1 hy.1 hpos ha hi) (price_pos _ _).le) (rate_pos ha').le

end Wits.Gaussian.Stage
