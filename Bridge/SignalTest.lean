module

public import Bridge.Construction
public import Wits.V11ProposedLaw

@[expose] public section

/-! Section 3.4. Testing a proposed first control law. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian Wits.Search

variable {p : Parameters} {a : Oracle.Plant}

theorem lower_eq (m : Oracle.Matches a p) (n : ℕ) :
    (((program a).lower n : ℚ) : ℝ) = V11.lower (Oracle.output m) n := by
  have h := ((Oracle.output m).rational_endpoints n).1
  rw [Oracle.program_scores m] at h
  exact h

theorem upper_eq (m : Oracle.Matches a p) (n : ℕ) :
    (((program a).upper n : ℚ) : ℝ) = V11.upper (Oracle.output m) n := by
  have h := ((Oracle.output m).rational_endpoints n).2
  rw [Oracle.program_scores m] at h
  exact h

theorem second_row (p : Parameters) {h : ℝ → ℝ} (hs : Parameters.smoothTwice (R h)) (c v : ℝ) :
    deriv^[2] (rowCost p.k h c) v = 2 * p.k ^ 2 + deriv (deriv (R h)) v := by
  have e1 : deriv (rowCost p.k h c) = fun u => 2 * p.k ^ 2 * (u - c) + deriv (R h) u := by
    funext u
    have h1 : HasDerivAt (fun u => p.k ^ 2 * (u - c) ^ 2) (p.k ^ 2 * (2 * (u - c))) u := by
      have := (((hasDerivAt_id u).sub_const c).pow 2).const_mul (p.k ^ 2)
      simpa using this
    have h2 := h1.add (hs.1 u).hasDerivAt
    have h3 : deriv (rowCost p.k h c) u = p.k ^ 2 * (2 * (u - c)) + deriv (R h) u := h2.deriv
    rw [h3]
    ring
  change deriv (deriv (rowCost p.k h c)) v = _
  rw [e1]
  have h1 : HasDerivAt (fun u => 2 * p.k ^ 2 * (u - c)) (2 * p.k ^ 2) v := by
    simpa using ((hasDerivAt_id v).sub_const c).const_mul (2 * p.k ^ 2)
  exact (h1.add (hs.2.1 v).hasDerivAt).deriv

/-- Theorem 3.5 for the program applied to any matching rational input, with the constants
of the library. -/
theorem signal_test_program (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) {a : Oracle.Plant}
    (m : Oracle.Matches a ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩) (c₁ c₂ : ℝ)
    (hc : ∀ e, V11.psi ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩ e = √(c₁ * √e + c₂ * e)) :
    let P := program a
    let refit : ℕ → ℝ → ℝ := fun n => fittedReceiver σ (P.signalLaw n)
    let Γ : ℕ → (ℝ → ℝ) → ℝ := fun n a => cost k σ a (refit n) - P.lower n
    let Ψ : ℝ → ℝ := fun e => √(c₁ * √e + c₂ * e)
    (∀ n a, Measurable a → Integrable (fun x => a x ^ 2) (source σ) →
      actionDist σ a (fittedReceiver σ a) (P.signalLaw n) (refit n) ≤
        √(Γ n a) + Ψ (Γ n a) + Ψ (P.upper n - P.lower n)) ∧
    ∃ t h : ℝ → ℝ, Admissible σ t h ∧ cost k σ t h = optimalCost k σ ∧
      (∀ y, Tendsto (fun n => P.receiverLaw n y) atTop (𝓝 (h y))) ∧
      Tendsto (fun n => actionDist σ (P.signalLaw n) (P.receiverLaw n) t h) atTop (𝓝 0) ∧
      (∀ x, Tendsto t (𝓝[>] x) (𝓝 (t x))) ∧
      (∀ a : ℕ → ℝ → ℝ, (∀ n, Measurable (a n)) →
        (∀ n, Integrable (fun x => a n x ^ 2) (source σ)) →
        (Tendsto (fun n => actionDist σ (a n) (fittedReceiver σ (a n)) t h) atTop (𝓝 0) ↔
          Tendsto (fun n => Γ n (a n)) atTop (𝓝 0))) ∧
      ∃ B : ℕ → ℝ → ℝ,
        (∀ n x, IsGreatest {v | MinimizesAt k (refit n) x v} (B n x)) ∧
        Tendsto (fun n => Γ n (B n)) atTop (𝓝 0) ∧
        Tendsto (fun n => actionDist σ (B n) (fittedReceiver σ (B n)) t h) atTop (𝓝 0) ∧
        (∀ I : Set ℝ, IsCompact I → (∀ x ∈ I, AnalyticAt ℝ t x) →
          (∀ x ∈ I, ∀ v, MinimizesAt k h x v → v = t x) →
          (∀ᶠ n in atTop, ∀ x ∈ I, AnalyticAt ℝ (B n) x) ∧
          ∀ i ≤ 2, TendstoUniformlyOn (fun n => deriv^[i] (B n)) (deriv^[i] t) atTop I) ∧
        ∀ c a b : ℝ, a < b → {v | MinimizesAt k h c v} = {a, b} →
          0 < deriv^[2] (rowCost k h c) a → 0 < deriv^[2] (rowCost k h c) b →
          ApproachesSwitch B c a b := by
  intro P refit Γ Ψ
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  let w := Oracle.output m
  have o : optimalCost k σ = p.optimum := optimal_eq p
  have hU (n : ℕ) : P.signalLaw n = w.U n := signalLaw_eq m n
  have hr (n : ℕ) : refit n = V11.refitted w n := by
    change p.fit (P.signalLaw n) = p.fit (w.U n)
    rw [hU]
  have hΓ (n : ℕ) (b : ℝ → ℝ) : Γ n b = V11.Gamma w n b := by
    change p.cost b (refit n) - ((P.lower n : ℚ) : ℝ) = _
    rw [hr, lower_eq m]
    rfl
  have hΨ (e : ℝ) : Ψ e = V11.psi p e := (hc e).symm
  obtain ⟨h1, r, h2, _, h3, h4, h5, B, h6, h7, h8, h9, h10⟩ := V11.theorem_3_8 w
  obtain ⟨r', hr', _, _, hcon⟩ := main_output m
  have he : r' = r := by
    refine tendsto_nhds_unique hr' ?_
    rw [selected_eq m]
    exact h2.congr fun n => Machine.identical_selection w.rational_input n
  subst he
  have hB (n : ℕ) : V11.Signal p (B n) := by
    obtain ⟨B', hB'⟩ := V11.stage_curves w
    have e : B n = B' n := funext fun x =>
      le_antisymm (((hB' n).1 x).2 _ (h6 n x).1) ((h6 n x).2 _ ((hB' n).1 x).1)
    rw [e]
    exact (hB' n).2.1
  refine ⟨fun n b hb hb' => ?_, p.T r', p.d r', (admissible_iff p).mpr h3, h4.trans o.symm,
    hcon.receiver, dist_of_limits hcon.actions, ?_, fun b hb hb' => ?_, B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΓ, hΨ, hΨ, hU, hr, lower_eq m, upper_eq m]
    exact h1 n b ⟨hb, hb'⟩
  · exact Wits.right_continuous p.Kpos (p.family.cont (profile r')) (p.signal_last r')
  · refine (dist_tendsto_iff p (fun n => V11.fit_ok ⟨hb n, hb' n⟩) h3).trans ?_
    simp only [hΓ]
    exact h5 b fun n => ⟨hb n, hb' n⟩
  · intro n x
    rw [hr]
    exact h6 n x
  · simp only [hΓ]
    exact h7
  · exact (dist_tendsto_iff p (fun n => V11.fit_ok (hB n)) h3).mpr h8
  · intro I hI ha hu
    have h := h9 I hI ha hu
    refine ⟨?_, fun i hi => ?_⟩
    · filter_upwards [h 1 one_pos] with n hn x hx using (hn x hx).1
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [h ε hε] with n hn x hx
      obtain ⟨_, e0, e1, e2⟩ := hn x hx
      rw [dist_comm, Real.dist_eq]
      interval_cases i
      · exact e0
      · exact e1
      · exact e2
  · intro c b d hbd hset hb hd
    have hs := p.decoded_smooth r'
    rw [show k = p.k from rfl, second_row p hs] at hb hd
    have hmem (v : ℝ) : Wits.Opt (p.k ^ 2) (R (p.d r')) c v ↔ v = b ∨ v = d := by
      have := Set.ext_iff.mp hset v
      exact this
    obtain ⟨δ, hδ, ht⟩ := h10 c b d ⟨hbd, (hmem b).mpr (Or.inl rfl), (hmem d).mpr (Or.inr rfl),
      fun v hv => (hmem v).mp hv, hb, hd⟩
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    filter_upwards [ht ε hε] with n hn
    obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := hn
    exact ⟨y, y1, sub_pos.mpr y2, fun z hz hz' => y3 z hz (sub_pos.mp hz'), y4, y5, y6⟩

theorem signal_test (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (f g : ℕ → ℚ) (hf : Approximates f k)
      (hg : Approximates g σ),
    let P := construct f g ⟨k, hk, hf⟩ ⟨σ, hσ, hg⟩
    let refit : ℕ → ℝ → ℝ := fun n => fittedReceiver σ (P.signalLaw n)
    let Γ : ℕ → (ℝ → ℝ) → ℝ := fun n a => cost k σ a (refit n) - P.lower n
    let Ψ : ℝ → ℝ := fun e => √(c₁ * √e + c₂ * e)
    (∀ n a, Measurable a → Integrable (fun x => a x ^ 2) (source σ) →
      actionDist σ a (fittedReceiver σ a) (P.signalLaw n) (refit n) ≤
        √(Γ n a) + Ψ (Γ n a) + Ψ (P.upper n - P.lower n)) ∧
    ∃ t h : ℝ → ℝ, Admissible σ t h ∧ cost k σ t h = optimalCost k σ ∧
      (∀ y, Tendsto (fun n => P.receiverLaw n y) atTop (𝓝 (h y))) ∧
      Tendsto (fun n => actionDist σ (P.signalLaw n) (P.receiverLaw n) t h) atTop (𝓝 0) ∧
      (∀ x, Tendsto t (𝓝[>] x) (𝓝 (t x))) ∧
      (∀ a : ℕ → ℝ → ℝ, (∀ n, Measurable (a n)) →
        (∀ n, Integrable (fun x => a n x ^ 2) (source σ)) →
        (Tendsto (fun n => actionDist σ (a n) (fittedReceiver σ (a n)) t h) atTop (𝓝 0) ↔
          Tendsto (fun n => Γ n (a n)) atTop (𝓝 0))) ∧
      ∃ B : ℕ → ℝ → ℝ,
        (∀ n x, IsGreatest {v | MinimizesAt k (refit n) x v} (B n x)) ∧
        Tendsto (fun n => Γ n (B n)) atTop (𝓝 0) ∧
        Tendsto (fun n => actionDist σ (B n) (fittedReceiver σ (B n)) t h) atTop (𝓝 0) ∧
        (∀ I : Set ℝ, IsCompact I → (∀ x ∈ I, AnalyticAt ℝ t x) →
          (∀ x ∈ I, ∀ v, MinimizesAt k h x v → v = t x) →
          (∀ᶠ n in atTop, ∀ x ∈ I, AnalyticAt ℝ (B n) x) ∧
          ∀ i ≤ 2, TendstoUniformlyOn (fun n => deriv^[i] (B n)) (deriv^[i] t) atTop I) ∧
        ∀ c a b : ℝ, a < b → {v | MinimizesAt k h c v} = {a, b} →
          0 < deriv^[2] (rowCost k h c) a → 0 < deriv^[2] (rowCost k h c) b →
          ApproachesSwitch B c a b := by
  let p : Parameters := ⟨k, σ, hk, hσ, Wits.RationalOrder.states⟩
  have h1 := V11.Field.coeff_pos p
  have h2 := V11.Field.scale_nn p
  refine ⟨8 * (V11.Field.coeff p + 2 * V11.Field.scale p), 8 * V11.Field.coeff p + 4,
    by positivity, by positivity, fun f g hf hg => ?_⟩
  exact signal_test_program k σ hk hσ (Oracle.entered _ _ _ (shifted hf) (shifted hg)) _ _
    fun _ => rfl

end Witsenhausen.Bridge

end
