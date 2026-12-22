/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpLimits

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

theorem budget_t {B : ℝ} (hb : 0 < B) :
    Tendsto (fun e => Real.sqrt (e/B)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono
    (fun _ he => Real.sqrt_pos.mpr (div_pos he hb))⟩
  simpa using ((tendsto_id.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).div_const B).sqrt

theorem choose_slack {A K : ℝ} (hk : 0 < K) (hb : 0 ≤ b) (h : b < 2/K*A) :
    ∃ B, 0 < B ∧ 2*K*A < B ∧ b*B < (2*A)^2 := by
  have h1 : b*K < 2*A := (lt_div_iff₀ hk).mp (by rwa [div_mul_eq_mul_div] at h)
  have ha : 0 < A := by nlinarith [mul_nonneg hb hk.le]
  have h2 : b*(2*K*A) < (2*A)^2 := by nlinarith [mul_lt_mul_of_pos_right h1 ha]
  have hh : ∀ᶠ z in 𝓝[>] (2*K*A), b*z < (2*A)^2 :=
    ((continuous_const.mul continuous_id').continuousWithinAt).eventually (gt_mem_nhds h2)
  obtain ⟨B,hB,hB'⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact ⟨B,lt_trans (by positivity : 0 < 2*K*A) hB,hB,hB'⟩

theorem spend (ht : T ∈ p.canonical) (hb : 0 ≤ b) (h : b < 2/p.k^2*subtotal p T i C) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ r, (∀ c ∈ C, legal (posQ p c) (radQ p T i r c)) ∧
      separate C (posQ p) (radQ p T i r) ∧ costs p T i C r ≤ e ∧ b*e < diffs p T i C r ^ 2 := by
  obtain ⟨B,hB,he,hd⟩ := choose_slack p.Kpos hb h
  have he' := (costs_limit ht i C).eventually_lt_const he
  have hd' := ((diffs_limit ht i C).pow 2).eventually_const_lt hd
  have h0 := budget_t hB
  filter_upwards [eventually_mem_nhdsWithin,h0.eventually (rad_legal p i C),
    h0.eventually (rad_separate p i C),h0.eventually he',h0.eventually hd'] with e he hl hs h1 h2
  let r := Real.sqrt (e/B)
  have he0 : 0 < e := he
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos he0 hB)
  have hr' : B*r^2 = e := by rw [show r^2 = e/B from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hB.ne']
  change costs p T i C r / r^2 < B at h1
  change b*B < (diffs p T i C r / r)^2 at h2
  rw [div_pow,lt_div_iff₀ (by positivity)] at h2
  refine ⟨r,hl,hs,((div_lt_iff₀ (by positivity)).mp h1).le.trans_eq hr',?_⟩
  rwa [mul_assoc,hr'] at h2

theorem match_budget (ht : T ∈ p.canonical) (hb : 0 ≤ b)
    (h : b < 2/p.k^2*subtotal p T i C) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ S, Admissible p.source S (p.fit T) ∧
      p.obs S = p.obs T ∧ delta p S (p.fit T) ≤ e ∧
      b*e < (actionPart p i S (p.fit T) T (p.fit T))^2 := by
  filter_upwards [spend ht hb h] with e he
  obtain ⟨r,hl,hs,hc,hd⟩ := he
  obtain ⟨w,hw⟩ := shuffle_exists hl hs
  obtain ⟨ha,ho⟩ := relabel_valid ht hw.law
  have hv := exchange_values ht hl hs hw
  refine ⟨_,ha,ho,hv.1.le.trans hc,?_⟩
  rw [hv.2 i]
  exact hd

end Wits.Gaussian.Sharp
