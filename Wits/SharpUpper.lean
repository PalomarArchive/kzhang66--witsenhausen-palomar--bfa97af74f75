/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpProject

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
variable {η t : ℝ} {N : ℕ}

theorem ratio_est (ht : T ∈ p.canonical) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e > 0, e = (sharpRate p T/4+b)*t^2 →
      ratio p T e ≤ (1+t)^2*(4*(sharpRate p T/4+b)) := by
  filter_upwards [price_actions ht false hb,price_actions ht true hb,eventually_mem_nhdsWithin]
    with t hf hg ht0
  have ht' : 0 < t := ht0
  intro e he heq
  apply ratio_upper ht he
  intro x hx
  have hn := comp_nonneg hx
  obtain ⟨S,d,ha,ho,hd,rfl⟩ := hx
  let y := p.act S d T (p.fit T)
  obtain ⟨j,hj⟩ : ∃ j, y^2 = actionPart p j S d T (p.fit T) := by
    unfold y act
    rcases max_choice (Real.sqrt (actionPart p false S d T (p.fit T)))
      (Real.sqrt (actionPart p true S d T (p.fit T))) with h|h
    · exact ⟨false,(congrArg (fun a => a^2) h).trans (Real.sq_sqrt (part_min ..))⟩
    exact ⟨true,(congrArg (fun a => a^2) h).trans (Real.sq_sqrt (part_min ..))⟩
  have h1 : t*y^2 ≤ (1+t)*(e+(sharpRate p T/4+b)*t^2) := by
    rw [hj]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left hd _) (by positivity))
    cases j
    · exact hf S d ha ho
    exact hg S d ha ho
  have h2 := pow_le_pow_left₀ (show 0 ≤ t*y^2 by positivity) h1 2
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  change t^2*y^4 ≤ _
  rw [heq] at h2 ⊢
  linarith only [h2]

theorem sharpRate_nn (p : Parameters) (T : ℝ → ℝ) : 0 ≤ sharpRate p T :=
  le_max_of_le_left (mul_nonneg (div_nonneg (by norm_num) p.Kpos.le)
    (tsum_nonneg (fun c => price_nn p false c)))

theorem sharp_upper (ht : T ∈ p.canonical) (hb : sharpRate p T < b) :
    ∀ᶠ e in 𝓝[>] 0, ratio p T e < b := by
  let d := (b-sharpRate p T)/8
  have hd : 0 < d := by unfold d;linarith
  let B := sharpRate p T/4+d
  have hB : 0 < B := add_pos_of_nonneg_of_pos (div_nonneg (sharpRate_nn p T) (by norm_num)) hd
  have hv : (1+(0:ℝ))^2*(4*B) < b := by unfold B d;linarith
  have hc : Continuous (fun t : ℝ => (1+t)^2*(4*B)) := by fun_prop
  have hh := ((hc.tendsto 0).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).eventually_lt_const hv
  filter_upwards [eventually_mem_nhdsWithin,(budget_t hB).eventually (ratio_est ht hd),
    (budget_t hB).eventually hh] with e he h1 h2
  apply lt_of_le_of_lt (h1 e he ?_) h2
  change e = B*(Real.sqrt (e/B))^2
  rw [Real.sq_sqrt (div_nonneg (show 0 < e from he).le hB.le),mul_div_cancel₀ _ hB.ne']

theorem sharp_limit (ht : T ∈ p.canonical) :
    Tendsto (ratio p T) (𝓝[>] 0) (𝓝 (sharpRate p T)) :=
  tendsto_order.mpr ⟨fun _ => sharp_lower ht,fun _ => sharp_upper ht⟩

end Wits.Gaussian.Sharp
