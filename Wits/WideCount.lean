/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideBalance

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem charge_limit {X : ℕ → ℝ} {C b₀ : ℝ}
    (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical)
    (hM : 0 < M) (hC : 0 ≤ C) (hb : C ≤ b₀) (hb' : b₀ < 4) (hw : 0 < w)
    (hh : ∀ b, b₀ < b → b < 4 → ∀ᶠ n in atTop,
      (b-C)*frequency (P n) (U n) (A n) M b + w * X n ≤ variation (P n) (U n) M) :
    upperAt X (C*(M/2)/w) := by
  intro r hr
  let f := fun z : ℝ => (4-z-C)*(M/2-z)+w*r
  have hx : 2*M < f 0 := by unfold f;linarith only [(div_lt_iff₀ hw).mp hr]
  have hf : Continuous f := by unfold f; fun_prop
  have ht := (hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hex : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z ∧ z < 4-b₀ ∧ 2*M < f z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hb')),
      ht.eventually (lt_mem_nhds hx)] with e he he' he''
    exact ⟨he,he',he''⟩
  obtain ⟨z,hz,hz',hz''⟩ := hex.exists
  have hb1 : b₀ < 4-z := by linarith
  have hb2 : 4-z < 4 := by linarith
  have hb3 := hb.trans_lt hb1
  filter_upwards [many hg hc hM (hC.trans_lt hb3) hb2 (M/2-z) (by linarith),
    variation_limit hg hc hM (f z) hz'',hh (4-z) hb1 hb2] with n h1 h2 h3
  by_contra! hn
  unfold f at h2
  linarith only [mul_lt_mul_of_pos_left h1 (sub_pos.mpr hb3),h2,h3,mul_le_mul_of_nonneg_left hn hw.le]

theorem frequency_limit (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical) (hM : 0 < M)
    (hγ : 0 < γ) (hγ' : γ < 4) :
    Tendsto (fun n => frequency (P n) (U n) (A n) M γ) atTop (𝓝 (M/2)) := by
  refine tendsto_order.mpr ⟨many hg hc hM hγ hγ',?_⟩
  have hv : γ*(M/2)/γ = M/2 := by field_simp
  have hu := charge_limit (X := fun n => frequency (P n) (U n) (A n) M γ)
    hg hc hM hγ.le le_rfl hγ' hγ
    (fun b _ _ => Eventually.of_forall fun n => freq_balance (hc n) (A n) γ b M)
  rwa [hv] at hu

theorem unusual_limit (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical) (hM : 0 < M)
    (hγ : 0 < γ) (he : 0 < η) :
    Tendsto (fun n => shareBad (P n) (U n) (A n) M γ η) atTop (𝓝 0) := by
  have hpos := hg.large.eventually (eventually_gt_atTop 0)
  refine tendsto_order.mpr ⟨fun r hr => ?_,?_⟩
  · filter_upwards [hpos] with n hn
    apply hr.trans_le
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hn.le (P n).hs.le)
  have hu := charge_limit (X := fun n => shareBad (P n) (U n) (A n) M γ η)
    hg hc hM (le_refl 0) (le_max_left 0 (4-η)) (by exact max_lt (by norm_num) (by linarith))
    (lt_min hγ he)
  simp only [zero_mul,zero_div,sub_zero] at hu
  apply hu
  intro b hb hb'
  filter_upwards [hpos] with n ha
  exact bad_balance (hc n) ha (lt_of_le_of_lt (le_max_left _ _) hb)
    ((le_max_right _ _).trans hb.le) hb' M γ

end Wits.Gaussian.Wide
