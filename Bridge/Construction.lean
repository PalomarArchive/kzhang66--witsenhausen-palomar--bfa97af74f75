module

public import Bridge.Program
public import Wits.V14AllOptimalPairs
public import Wits.CoverStop

@[expose] public section

/-! Sections 3.2 and 3.3. Guarantees for the output of the program. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian Wits.Search

variable {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p)

include m in
/-- The error bounds for the table of one description hold for each of its extensions. -/
theorem evaluation (n : ℕ) (r : Stream) :
    p.orderedModel.Evaluation n (Oracle.rad a n) r
      ((program a).score n ((program a).description n r))
      ((program a).signal n ((program a).description n r)).law
      ((program a).receiver n ((program a).description n r)).law := by
  obtain ⟨v, hv, he⟩ := (Oracle.output m).eval n r
  have h : (program a).score n ((program a).description n r) = v := by
    exact_mod_cast (show (((program a).score n ((program a).description n r) : ℚ) : ℝ) = v from hv)
  rw [signal_eq m, receiver_eq m, h]
  exact he

theorem eta_eq (n : ℕ) : η n = (1 / 2 : ℝ) ^ (n + 4) := rfl

theorem tau_tendsto : Tendsto Parameters.tau atTop (𝓝 0) := by
  have h := eta_lim.div_const 100
  rw [zero_div] at h
  exact h

theorem uniform_evaluation_program (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) {a : Oracle.Plant}
    (m : Oracle.Matches a ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩) :
    let P := program a
    let x : ℕ → ℝ := fun j => P.state j
    Function.Bijective P.state ∧ StrictMono P.size ∧ (∃ C, ∀ n, P.size n ≤ C * (n + 1)) ∧
    (∀ n r, Admissible σ (P.signal n (P.description n r)).law
        (P.receiver n (P.description n r)).law ∧
      |(P.score n (P.description n r) : ℝ) - objective k σ x r| ≤ (1 / 2) ^ (n + 4) / 2 ∧
      cost k σ (P.signal n (P.description n r)).law (P.receiver n (P.description n r)).law ≤
        P.score n (P.description n r) + (1 / 2) ^ (n + 4) / 2) ∧
    (∃ C : ℝ, ∀ n r y, |(P.signal n (P.description n r)).law y| ≤ C * (1 + |y|) ∧
      |(P.receiver n (P.description n r)).law y| ≤ C * (1 + |y|)) ∧
    (∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r y, |y| ≤ M →
      |(P.receiver n (P.description n r)).law y - encodedReceiver σ r y| < ε) ∧
    (∀ M : ℝ, ∀ᶠ n in atTop, ∃ E : Finset ℚ, ∀ r y, |y| ≤ M → (∀ q ∈ E, y ≠ q) →
      excess k (encodedReceiver σ r) y ((P.signal n (P.description n r)).law y) ≤
        9 * ((1 / 2) ^ (n + 4) / 100)) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ r,
      |(P.signal n (P.description n r)).law (x j) - prescribedValue k σ r j (x j)| < ε := by
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  intro P x
  have hx (j : ℕ) : x j = p.x j := rfl
  have E (n : ℕ) (r : Stream) := evaluation m n r
  have hr (r : Stream) : encodedReceiver σ r = p.d r := encodedReceiver_eq p r
  have hF (r : Stream) : objective k σ x r = p.F r := objective_eq p r
  have hrad : Tendsto (fun n => (Oracle.rad a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (radius_tendsto m)
  have hτ := tau_tendsto
  have ht (n : ℕ) : 0 < Parameters.tau n := by
    unfold Parameters.tau
    have := eta_pos n
    positivity
  have he (n : ℕ) : 18 * Parameters.tau n ≤ (1 / 2 : ℝ) ^ (n + 4) / 2 := by
    rw [← eta_eq]
    unfold Parameters.tau
    linarith [eta_pos n]
  obtain ⟨h1, _, C, hC⟩ := Oracle.plan_correct m
  refine ⟨⟨(Function.LeftInverse.injective Wits.RationalOrder.index_at),
      fun q => ⟨_, Wits.RationalOrder.at_index q⟩⟩, h1, ⟨C, hC⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r
    refine ⟨(admissible_iff p).mpr (E n r).adm, ?_, ?_⟩
    · rw [hF]
      exact (E n r).score.trans (he n)
    · exact (E n r).cost.trans (by linarith [he n, ht n])
  · refine ⟨max 2 (max (p.D + 1 / p.k + 1) (2 * (σ + 1) + 1)), fun n r y => ?_⟩
    have hc := le_max_left (2 : ℝ) (max (p.D + 1 / p.k + 1) (2 * (σ + 1) + 1))
    have hc' := le_max_right (2 : ℝ) (max (p.D + 1 / p.k + 1) (2 * (σ + 1) + 1))
    have b1 := (le_max_left (p.D + 1 / p.k + 1) (2 * (σ + 1) + 1)).trans hc'
    have b2 := (le_max_right (p.D + 1 / p.k + 1) (2 * (σ + 1) + 1)).trans hc'
    have hy := mul_le_mul_of_nonneg_right hc (abs_nonneg y)
    exact ⟨((E n r).sig y).trans
      (by change 2 * |y| + (p.D + 1 / p.k + 1) ≤ _; linarith), ((E n r).receiver.growth y).trans
      (by change 2 * |y| + 2 * (σ + 1) + 1 ≤ _; linarith)⟩
  · intro M ε hε
    filter_upwards [hrad.eventually_ge_atTop M, hrad.eventually_ge_atTop 1,
      hτ.eventually (gt_mem_nhds hε)] with n hn hn' hn'' r y hy
    rw [hr]
    refine ((E n r).receiver.uniform y (hy.trans hn)).trans_lt ?_
    refine lt_of_le_of_lt ?_ hn''
    unfold Cutoff.precision
    have h2 : (1 : ℝ) ≤ Oracle.rad a n + (σ + 1) + 1 := by linarith
    have h3 : (0 : ℝ) < 20 * (Oracle.rad a n + (σ + 1) + 1) := by linarith
    rw [← mul_div_assoc]
    refine (div_le_iff₀ h3).mpr ?_
    change 2 * Parameters.tau n ≤ Parameters.tau n * (20 * (Oracle.rad a n + (σ + 1) + 1))
    nlinarith [ht n]
  · intro M
    filter_upwards [hrad.eventually_ge_atTop (8 * M)] with n hn
    refine ⟨(Finset.range (Parameters.gridN (Oracle.rad a n))).image
      Wits.RationalOrder.atIndex, fun r y hy hq => ?_⟩
    have hg := (E n r).gap y (by linarith) (fun j hj => by
      have := hq (Wits.RationalOrder.atIndex j) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
      exact this)
    rw [show excess k (encodedReceiver σ r) y _ = p.gap r y _ from gap_eq p r y _]
    exact hg
  · intro j ε hε
    have h2 : Tendsto (fun n => 2 * Parameters.tau n) atTop (𝓝 0) := by
      simpa using hτ.const_mul 2
    filter_upwards [hrad.eventually_ge_atTop (8 * |x j|), (radius_tendsto m).eventually_gt_atTop j,
      h2.eventually (gt_mem_nhds hε)] with n hn hn' hn'' r
    rw [show prescribedValue k σ r j (x j) = p.family.tests.V r j from prescribed_eq p r j]
    refine ((E n r).prescribed j ⟨?_, ?_⟩).trans_lt hn''
    · unfold Parameters.gridN
      nlinarith
    · change |x j| ≤ _
      linarith

theorem uniform_evaluation (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    let x : ℕ → ℝ := fun j => P.state j
    Function.Bijective P.state ∧ StrictMono P.size ∧ (∃ C, ∀ n, P.size n ≤ C * (n + 1)) ∧
    (∀ n r, Admissible σ (P.signal n (P.description n r)).law
        (P.receiver n (P.description n r)).law ∧
      |(P.score n (P.description n r) : ℝ) - objective k σ x r| ≤ (1 / 2) ^ (n + 4) / 2 ∧
      cost k σ (P.signal n (P.description n r)).law (P.receiver n (P.description n r)).law ≤
        P.score n (P.description n r) + (1 / 2) ^ (n + 4) / 2) ∧
    (∃ C : ℝ, ∀ n r y, |(P.signal n (P.description n r)).law y| ≤ C * (1 + |y|) ∧
      |(P.receiver n (P.description n r)).law y| ≤ C * (1 + |y|)) ∧
    (∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r y, |y| ≤ M →
      |(P.receiver n (P.description n r)).law y - encodedReceiver σ r y| < ε) ∧
    (∀ M : ℝ, ∀ᶠ n in atTop, ∃ E : Finset ℚ, ∀ r y, |y| ≤ M → (∀ q ∈ E, y ≠ q) →
      excess k (encodedReceiver σ r) y ((P.signal n (P.description n r)).law y) ≤
        9 * ((1 / 2) ^ (n + 4) / 100)) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ r,
      |(P.signal n (P.description n r)).law (x j) - prescribedValue k σ r j (x j)| < ε :=
  uniform_evaluation_program k σ hk hσ (Oracle.entered _ _ _ (shifted hf) (shifted hg))

theorem selection_rule_program (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) {a : Oracle.Plant}
    (m : Oracle.Matches a ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩) :
    let P := program a
    P.selected 0 = (fun _ => false) ∧
    (∀ n, IsLeast {r : Lex Stream | P.description n (ofLex r) = ofLex r ∧
      P.Passes n (ofLex r) ∧ toLex (P.selected n) ≤ r} (toLex (P.selected (n + 1)))) ∧
    ∀ n, ∃ r, (∀ t, P.score n (P.description n r) ≤ P.score n (P.description n t)) ∧
      P.lower n = P.score n (P.description n r) - (1 / 2) ^ (n + 4) / 2 ∧
      P.upper n = P.score n (P.description n r) + 7 * (1 / 2) ^ (n + 4) / 2 := by
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  intro P
  let e := (Oracle.output m).e
  have hs : P.selected = e.seq := selected_eq m
  have iff (n : ℕ) (r : Stream) : (P.description n r = r ∧ P.Passes n r ∧
      toLex (P.selected n) ≤ toLex r) ↔ e.Eligible n (e.seq n) r := by
    rw [passes_iff m, hs, ← before_iff]
    rfl
  refine ⟨rfl, fun n => ?_, fun n => ?_⟩
  · obtain ⟨h1, h2⟩ := e.rule n
    rw [hs]
    rw [← hs]
    constructor
    · change P.description n (P.selected (n + 1)) = P.selected (n + 1) ∧ _ ∧ _
      refine (iff n _).mpr ?_
      rw [hs]
      exact h1
    · intro r hr
      have hr' := h2 (ofLex r) ((iff n (ofLex r)).mp hr)
      rw [hs]
      exact (before_iff _ _).mp hr'
  · obtain ⟨hl, hu⟩ := (Oracle.output m).rational_endpoints n
    rw [Oracle.program_scores m] at hl hu
    refine ⟨(e.min_score n).choose, fun t => ?_, ?_, ?_⟩
    · have := (e.min_score n).choose_spec t
      exact_mod_cast (show ((P.score n (P.description n (e.min_score n).choose) : ℚ) : ℝ) ≤
        P.score n (P.description n t) from this)
    · have h : ((P.lower n : ℚ) : ℝ) = ((P.score n (P.description n (e.min_score n).choose) -
          (1 / 2) ^ (n + 4) / 2 : ℚ) : ℝ) := by
        push_cast
        exact hl
      exact_mod_cast h
    · have h : ((P.upper n : ℚ) : ℝ) = ((P.score n (P.description n (e.min_score n).choose) +
          7 * (1 / 2) ^ (n + 4) / 2 : ℚ) : ℝ) := by
        push_cast
        exact hu
      exact_mod_cast h

theorem selection_rule (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    P.selected 0 = (fun _ => false) ∧
    (∀ n, IsLeast {r : Lex Stream | P.description n (ofLex r) = ofLex r ∧
      P.Passes n (ofLex r) ∧ toLex (P.selected n) ≤ r} (toLex (P.selected (n + 1)))) ∧
    ∀ n, ∃ r, (∀ t, P.score n (P.description n r) ≤ P.score n (P.description n t)) ∧
      P.lower n = P.score n (P.description n r) - (1 / 2) ^ (n + 4) / 2 ∧
      P.upper n = P.score n (P.description n r) + 7 * (1 / 2) ^ (n + 4) / 2 :=
  selection_rule_program k σ hk hσ (Oracle.entered _ _ _ (shifted hf) (shifted hg))

/-- Separate mean square limits of the two actions give convergence of the action distance. -/
theorem dist_of_limits {s d : ℕ → ℝ → ℝ} {t h : ℝ → ℝ} (l : V14.ActionLimits p s d t h) :
    Tendsto (fun n => actionDist p.σ (s n) (d n) t h) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ x, (s n x - t x) ^ 2 ∂p.source) atTop (𝓝 0) := by
    refine l.first.congr fun n => integral_congr_ae (.of_forall fun x => ?_)
    change (s n x - x - (t x - x)) ^ 2 = (s n x - t x) ^ 2
    ring
  have h2 := h1.sqrt.max l.second.sqrt
  simp only [Real.sqrt_zero, max_self] at h2
  exact h2

include m in
/-- The bounds and limits in Theorem 3.1 for matching inputs, with the selected stream. -/
theorem main_output :
    ∃ r, Tendsto (program a).selected atTop (𝓝 r) ∧
      (∀ u, p.orderedModel.F u = p.optimum → Before r u) ∧ p.orderedModel.F r = p.optimum ∧
      V14.Conclusion p (program a).signalLaw (program a).receiverLaw (program a).lower
        (program a).upper (p.orderedModel.T r) (p.orderedModel.d r) := by
  obtain ⟨_, _, _, r, hr, hs, hl, hc⟩ := V14.real_output m
  refine ⟨r, hr, hl, hs.minimizes, ?_⟩
  rw [show (program a).signalLaw = (Oracle.output m).U from funext (signalLaw_eq m),
    show (program a).receiverLaw = (Oracle.output m).d from funext (receiverLaw_eq m)]
  exact hc

theorem global_construction_program (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) {a : Oracle.Plant}
    (m : Oracle.Matches a ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩) :
    let P := program a
    (∀ n, Admissible σ (P.signalLaw n) (P.receiverLaw n) ∧
      (P.lower n : ℝ) ≤ optimalCost k σ ∧
      optimalCost k σ ≤ cost k σ (P.signalLaw n) (P.receiverLaw n) ∧
      cost k σ (P.signalLaw n) (P.receiverLaw n) ≤ P.upper n ∧
      P.upper n - P.lower n ≤ (1 / 2) ^ (n + 1)) ∧
    ∃ t h : ℝ → ℝ,
      (∀ x, ∃ A : ℕ → ℝ,
        (∀ j, Tendsto (fun n => 2 ^ j * ∫ z in x..x + (1 / 2) ^ j, (P.signalLaw n z - z))
          atTop (𝓝 (A j))) ∧
        Tendsto A atTop (𝓝 (t x - x))) ∧
      (∀ y, Tendsto (fun n => P.receiverLaw n y) atTop (𝓝 (h y))) ∧
      Admissible σ t h ∧ cost k σ t h = optimalCost k σ ∧
      (∀ s d, Admissible σ s d → cost k σ t h ≤ cost k σ s d) ∧
      Tendsto (fun n => actionDist σ (P.signalLaw n) (P.receiverLaw n) t h) atTop (𝓝 0) ∧
      (∀ x, ContinuousAt t x ∨ (∃ q : ℚ, x = q) →
        Tendsto (fun n => P.signalLaw n x) atTop (𝓝 (t x))) ∧
      TendstoLocallyUniformly P.receiverLaw h atTop ∧
      ∃ r : Stream, Tendsto P.selected atTop (𝓝 r) ∧
        t = encodedSignal k σ r ∧ h = encodedReceiver σ r ∧
        IsLeast {u : Lex Stream |
          objective k σ (fun j => P.state j) (ofLex u) = optimalCost k σ} (toLex r) := by
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  intro P
  obtain ⟨r, hr, hl, hm, hc⟩ := main_output m
  have o : optimalCost k σ = p.optimum := optimal_eq p
  rw [o]
  have hF : objective k σ (fun j => (P.state j : ℝ)) = p.F := funext (objective_eq p)
  refine ⟨fun n => ?_, p.T r, p.d r, hc.rightAverage, hc.receiver,
    (admissible_iff p).mpr hc.admissible, hc.optimal,
    fun s d hs => hc.global s d ((admissible_iff p).mp hs), dist_of_limits hc.actions,
    hc.signal, ?_, r, hr, (encodedSignal_eq p r).symm, (encodedReceiver_eq p r).symm, ?_⟩
  · obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := hc.stage n
    refine ⟨(admissible_iff p).mpr h1, h2, h3, h4, Rat.cast_le (K := ℝ) |>.mp ?_⟩
    push_cast
    exact h5
  · refine locally_uniform fun M ε hε => ?_
    exact hc.localUniform M ε hε
  · rw [hF]
    exact ⟨hm, fun u hu => (before_iff _ _).mp (hl (ofLex u) hu)⟩

theorem global_construction (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    (∀ n, Admissible σ (P.signalLaw n) (P.receiverLaw n) ∧
      (P.lower n : ℝ) ≤ optimalCost k σ ∧
      optimalCost k σ ≤ cost k σ (P.signalLaw n) (P.receiverLaw n) ∧
      cost k σ (P.signalLaw n) (P.receiverLaw n) ≤ P.upper n ∧
      P.upper n - P.lower n ≤ (1 / 2) ^ (n + 1)) ∧
    ∃ t h : ℝ → ℝ,
      (∀ x, ∃ A : ℕ → ℝ,
        (∀ j, Tendsto (fun n => 2 ^ j * ∫ z in x..x + (1 / 2) ^ j, (P.signalLaw n z - z))
          atTop (𝓝 (A j))) ∧
        Tendsto A atTop (𝓝 (t x - x))) ∧
      (∀ y, Tendsto (fun n => P.receiverLaw n y) atTop (𝓝 (h y))) ∧
      Admissible σ t h ∧ cost k σ t h = optimalCost k σ ∧
      (∀ s d, Admissible σ s d → cost k σ t h ≤ cost k σ s d) ∧
      Tendsto (fun n => actionDist σ (P.signalLaw n) (P.receiverLaw n) t h) atTop (𝓝 0) ∧
      (∀ x, ContinuousAt t x ∨ (∃ q : ℚ, x = q) →
        Tendsto (fun n => P.signalLaw n x) atTop (𝓝 (t x))) ∧
      TendstoLocallyUniformly P.receiverLaw h atTop ∧
      ∃ r : Stream, Tendsto P.selected atTop (𝓝 r) ∧
        t = encodedSignal k σ r ∧ h = encodedReceiver σ r ∧
        IsLeast {u : Lex Stream |
          objective k σ (fun j => P.state j) (ofLex u) = optimalCost k σ} (toLex r) :=
  global_construction_program k σ hk hσ (Oracle.entered _ _ _ (shifted hf) (shifted hg))

theorem all_optimal_pairs_program (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) {a : Oracle.Plant}
    (m : Oracle.Matches a ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩) :
    let P := program a
    (∀ r, (∀ n, P.Passes n r) ↔
      ∀ u, objective k σ (fun j => P.state j) r ≤ objective k σ (fun j => P.state j) u) ∧
    ∀ s h, Admissible σ s h →
      (cost k σ s h = optimalCost k σ ↔
        ∃ r, (∀ n, P.Passes n r) ∧ s =ᵐ[source σ] encodedSignal k σ r ∧
          h =ᵐ[volume] encodedReceiver σ r) := by
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  intro P
  let e := (Oracle.output m).e
  have o : optimalCost k σ = p.optimum := optimal_eq p
  have hF : objective k σ (fun j => (P.state j : ℝ)) = p.F := funext (objective_eq p)
  have hp (r : Stream) : (∀ n, P.Passes n r) ↔ ∀ u, p.F r ≤ p.F u := by
    simp only [show ∀ n, P.Passes n r ↔ e.pass n r from fun n => passes_iff m n r]
    exact e.all_tests r
  rw [o, hF]
  refine ⟨hp, fun s h hs => ?_⟩
  have hs' := (admissible_iff p).mp hs
  constructor
  · intro ho
    have hc : V14.AllPairs.policyClass p s h ∈ V14.AllPairs.optima p := ⟨s, h, hs', ho, rfl⟩
    rw [V14.AllPairs.pair_identity p] at hc
    obtain ⟨r, hr, he⟩ := hc
    refine ⟨r, (hp r).mpr hr, ?_⟩
    have hz : (s, h) ∈ V14.AllPairs.decode p r := by
      rw [he]
      exact ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
    rw [encodedSignal_eq p, encodedReceiver_eq p]
    exact hz
  · rintro ⟨r, hr, h1, h2⟩
    rw [encodedSignal_eq p] at h1
    rw [encodedReceiver_eq p] at h2
    have hd := (p.decoded r).1
    have hc : p.cost s h = p.cost (p.T r) (p.d r) :=
      same_cost (same_of_ae hs'.sig hs'.recv hd.sig hd.recv h1 h2) (p.k ^ 2)
    have hm := (p.best_iff r).mp ((hp r).mp hr)
    exact hc.trans (le_antisymm ((p.decoded r).2.1.trans hm.le) (p.decoded r).2.2)

theorem all_optimal_pairs (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    (∀ r, (∀ n, P.Passes n r) ↔
      ∀ u, objective k σ (fun j => P.state j) r ≤ objective k σ (fun j => P.state j) u) ∧
    ∀ s h, Admissible σ s h →
      (cost k σ s h = optimalCost k σ ↔
        ∃ r, (∀ n, P.Passes n r) ∧ s =ᵐ[source σ] encodedSignal k σ r ∧
          h =ᵐ[volume] encodedReceiver σ r) :=
  all_optimal_pairs_program k σ hk hσ (Oracle.entered _ _ _ (shifted hf) (shifted hg))

theorem action_cover_program (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) {a : Oracle.Plant}
    (m : Oracle.Matches a ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩) :
    let P := program a
    ∃ C D : ℕ, ∀ b : ℕ, 1 ≤ b → ∃ n : ℕ, b ≤ n + 1 ∧ n + 1 ≤ C * b ∧
      ∑ j ∈ Finset.range (n + 1), 2 ^ (2 * P.size j ^ 2) ≤ 2 ^ (D * b ^ 2) ∧
      ∀ t h, Admissible σ t h → cost k σ t h = optimalCost k σ →
        ∃ r, P.description n r = r ∧ P.Passes n r ∧
          Admissible σ (P.signal n r).law (P.receiver n r).law ∧
          cost k σ (P.signal n r).law (P.receiver n r).law ≤
            optimalCost k σ + 4 * (1 / 2) ^ (n + 4) ∧
          actionDist σ (P.signal n r).law (P.receiver n r).law t h < (1 / 2) ^ b := by
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  intro P
  let w := Oracle.output m
  have o : optimalCost k σ = p.optimum := optimal_eq p
  obtain ⟨z, hz⟩ := (Oracle.plan m.ordered).enclosures
  obtain ⟨C, D, h⟩ := w.linear_search
  refine ⟨C, D, fun b hb => ?_⟩
  obtain ⟨n, h1, h2, _, _, h3, h4⟩ := h z hz b hb
  refine ⟨n, h1, h2, ?_, fun t u ht hu => ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h3
    rw [Machine.words, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  obtain ⟨v, hv, _, _, h5, h6, h7⟩ := h4 t u ((admissible_iff p).mp ht) (hu.trans o)
  have hv' : Machine.bits v ∈ Parameters.retained w.e n := by
    rw [← w.all_survivors]
    exact mem_image_of_mem _ hv
  refine ⟨Machine.bits v, hv'.1, (passes_iff m n _).mpr hv'.2, ?_⟩
  rw [signal_eq m, receiver_eq m, o]
  exact ⟨(admissible_iff p).mpr h5, h6, h7⟩

theorem action_cover (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (f g : ℕ → ℚ)
    (hf : Approximates f k) (hg : Approximates g σ) :
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    ∃ C D : ℕ, ∀ b : ℕ, 1 ≤ b → ∃ n : ℕ, b ≤ n + 1 ∧ n + 1 ≤ C * b ∧
      ∑ j ∈ Finset.range (n + 1), 2 ^ (2 * P.size j ^ 2) ≤ 2 ^ (D * b ^ 2) ∧
      ∀ t h, Admissible σ t h → cost k σ t h = optimalCost k σ →
        ∃ r, P.description n r = r ∧ P.Passes n r ∧
          Admissible σ (P.signal n r).law (P.receiver n r).law ∧
          cost k σ (P.signal n r).law (P.receiver n r).law ≤
            optimalCost k σ + 4 * (1 / 2) ^ (n + 4) ∧
          actionDist σ (P.signal n r).law (P.receiver n r).law t h < (1 / 2) ^ b :=
  action_cover_program k σ hk hσ (Oracle.entered _ _ _ (shifted hf) (shifted hg))

end Witsenhausen.Bridge

end
