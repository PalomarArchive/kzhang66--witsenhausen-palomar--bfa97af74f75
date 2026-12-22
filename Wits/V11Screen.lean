/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Split

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open Search.Machine

theorem proposition_S20_1 {plan : p.Plan} (w : plan.Output) {V : ℕ → ℝ → ℝ} {s : ℕ → Bits}
    (ha : ∀ n, Admissible p.source (V n) (p.fit (V n))) (he : ∀ n, Encodes p (V n) (s n)) :
    Tendsto (fun n => fittedCost p (V n)) atTop (𝓝 p.optimum) ↔
      Tendsto (fun n => regret p (V n)) atTop (𝓝 0) ∧
      ∀ q, ∀ᶠ n in atTop, take (w.e.width q) (s n) ∈ survivors q (w.scores q) := by
  have hs (n) := eq_S20_1 (ha n) (he n)
  constructor
  · intro h
    have h0 : Tendsto (fun n => fittedCost p (V n) - p.optimum) atTop (𝓝 0) :=
      by simpa using h.sub_const p.optimum
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (hs n).2.1) (fun n => ?_), fun q => ?_⟩
    · rw [(hs n).1]
      exact le_add_of_nonneg_right (hs n).2.2
    filter_upwards [h0.eventually_lt_const (show 0 < 2*η q from mul_pos (by norm_num) (eta_pos q))]
      with n hn
    exact prefix_if_close w q (ha n) (he n) hn.le
  rintro ⟨hr,hp⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := (eta_lim.eventually_lt_const (show 0 < ε/8 by positivity)).exists
  filter_upwards [hr.eventually_lt_const (show 0 < ε/2 by positivity),hp q] with n hn hn'
  have hp' := (prefix_test w q (s n)).mp hn'
  have hq' : η q < ε/8 := hq
  have he' := (abs_le.mp (calibrated_score w q (s n))).1
  have h' := hs n
  unfold Data.pass at hp'
  rw [Real.dist_eq,abs_of_nonneg (by linarith [h'.1,h'.2.1,h'.2.2] :
      0 ≤ fittedCost p (V n) - p.optimum)]
  linarith only [hn,h'.1,hq',hp',he']

theorem available_encoding (hp : p.enumerates)
    {V : ℕ → ℝ → ℝ} (ha : ∀ n, Admissible p.source (V n) (p.fit (V n)))
    (hc : ∀ n, fittedCost p (V n) ≤ p.k^2*p.σ^2) :
    ∃ (plan : p.Plan) (w : plan.Output) (s : ℕ → Bits), (∀ n, Encodes p (V n) (s n)) ∧
      (Tendsto (fun n => fittedCost p (V n)) atTop (𝓝 p.optimum) ↔
        Tendsto (fun n => regret p (V n)) atTop (𝓝 0) ∧
        ∀ q, ∀ᶠ n in atTop, take (w.e.width q) (s n) ∈ survivors q (w.scores q)) := by
  obtain ⟨plan⟩ := p.plan_exists
  obtain ⟨w⟩ := plan.implementation hp
  choose s hs using fun n => encode_signal (ha n) (hc n)
  exact ⟨plan,w,s,hs,proposition_S20_1 w ha hs⟩

end Wits.Gaussian.V11
