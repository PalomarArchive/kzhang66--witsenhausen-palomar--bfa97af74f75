module

public import Bridge.Structure
public import Wits.SecondTheorem
public import Wits.RemoteTheorem
public import Wits.V13PackTheorem

@[expose] public section

/-! Section 4. Jumps of optimal signals. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian

theorem gap_support {μ : Measure ℝ} {a b : ℝ} (h : Wits.Dual.boundedGap μ a b) :
    a ∈ μ.support ∧ b ∈ μ.support ∧ Disjoint (Ioo a b) μ.support := by
  obtain ⟨_, h1, h2, h3⟩ := h
  exact ⟨support_iff.mpr h1, support_iff.mpr h2,
    disjoint_left.mpr fun v hv hs => h3 v hv (support_iff.mp hs)⟩

theorem two_jumps (k σ : ℝ) (hk : k ∈ Icc 0.1998 0.2002) (hσ : σ ∈ Icc 4.998 5.002)
    (t : ℝ → ℝ) (ht : t ∈ optimalSignals k σ) :
    (∃ c ∈ Ioo (-5.4) 5.4, 1 < jump t c ∧
      ∃ r ∈ Ioo (-18) 18, r ≠ c ∧ 1 / 2 < jump t r) ∧
    ∃ a b, 1 < b - a ∧ a ∈ ((source σ).map t).support ∧ b ∈ ((source σ).map t).support ∧
      Disjoint (Ioo a b) ((source σ).map t).support := by
  let p : Parameters := ⟨k, σ, by linarith [hk.1], by linarith [hσ.1], fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p] at ht
  obtain ⟨h1, a, b, h2, h3⟩ := Second.theorem_3_1 (p := p) ht hk.1 hk.2 hσ.1 hσ.2
  obtain ⟨h4, h5, h6⟩ := gap_support h2
  exact ⟨h1, a, b, h3, h4, h5, h6⟩

theorem two_discontinuities (k σ : ℝ) (hk : k ∈ Icc 0.1998 0.2002)
    (hσ : σ ∈ Icc 4.998 5.002) (s h : ℝ → ℝ) (ha : Admissible σ s h)
    (ho : cost k σ s h = optimalCost k σ) :
    ∃ t ∈ optimalSignals k σ, s =ᵐ[source σ] t ∧
      ∃ c ∈ Ioo (-5.4) 5.4, 1 < jump t c ∧ ¬ ContinuousAt s c ∧
        ∃ r ∈ Ioo (-18) 18, r ≠ c ∧ 1 / 2 < jump t r ∧ ¬ ContinuousAt s r := by
  let p : Parameters := ⟨k, σ, by linarith [hk.1], by linarith [hσ.1], fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p]
  exact (Second.all_optimal (p := p) ((admissible_iff p).mp ha) (ho.trans (optimal_eq p))
    hk.1 hk.2 hσ.1 hσ.2).1

theorem tail_jumps (k σ : ℝ) (hk : 0 < k) (hk' : k ≤ 0.21) (hσ : 4.99 ≤ σ) (t : ℝ → ℝ)
    (ht : t ∈ optimalSignals k σ) :
    ∀ᶠ ρ : ℝ in atTop,
      (∃ r ∈ Ioo ρ (2 * ρ), 1.075 / σ ^ 2 * |r| < jump t r) ∧
      ∃ r ∈ Ioo (-2 * ρ) (-ρ), 1.075 / σ ^ 2 * |r| < jump t r := by
  let p : Parameters := ⟨k, σ, hk, by linarith, fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p] at ht
  exact Remote.theorem_3_2 (p := p) hk' hσ ht

theorem small_weight_cost (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ)
    (hD : 16 ≤ Real.log (1 / k)) :
    let D := Real.log (1 / k)
    1 - 4 * (Real.log D / D) ≤ optimalCost k σ / (k ^ 2 * latticeError σ (4 * √D)) ∧
    optimalCost k σ / (k ^ 2 * latticeError σ (4 * √D)) ≤ 1 + 2 * (Real.log D / D) := by
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  rw [show optimalCost k σ = p.optimum from optimal_eq p]
  exact V13.Fin.Pack.theorem_4_3.1 p hD

theorem small_weight_jumps (k σ : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hσ : ∀ n, 0 < σ n)
    (t : ℕ → ℝ → ℝ) (ht : ∀ n, t n ∈ optimalSignals (k n) (σ n))
    (hk₀ : Tendsto k atTop (𝓝 0))
    (hσ₀ : Tendsto (fun n => σ n / √(Real.log (1 / k n))) atTop atTop) :
    let D : ℕ → ℝ := fun n => Real.log (1 / k n)
    Tendsto (fun n => optimalCost (k n) (σ n) / (k n ^ 2 * D n)) atTop (𝓝 (4 / 3)) ∧
    Tendsto (fun n => (∫ x, (t n x - x) ^ 2 ∂source (σ n)) / D n) atTop (𝓝 (4 / 3)) ∧
    Tendsto (fun n => (∫ x, risk (fittedReceiver (σ n) (t n)) (t n x) ∂source (σ n)) /
      (k n ^ 2 * D n)) atTop (𝓝 0) ∧
    ∀ A γ : ℝ, 0 < A → 0 < γ → γ < 4 →
      let large : ℕ → Set ℝ := fun n => {r | |r| ≤ A * σ n ∧ γ * √(D n) ≤ jump (t n) r}
      (∀ᶠ n in atTop, (large n).Finite) ∧
      Tendsto (fun n => ((large n).ncard : ℝ) / (A * σ n / (2 * √(D n)))) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n =>
          ({r ∈ large n | ε * √(D n) < |jump (t n) r - 4 * √(D n)|}.ncard : ℝ) /
            (σ n / √(D n))) atTop (𝓝 0) := by
  intro D
  let P : ℕ → Parameters := fun n => ⟨k n, σ n, hk n, hσ n, fun _ => 0⟩
  have hu (n : ℕ) : t n ∈ (P n).canonical := by
    rw [← signals_eq (P n)]
    exact ht n
  have ho (n : ℕ) : optimalCost (k n) (σ n) = (P n).optimum := optimal_eq (P n)
  have hb : Wide.broad P := ⟨hk₀, hσ₀⟩
  obtain ⟨h1, h2, h3, h4⟩ := V13.Fin.Pack.theorem_4_3.2 P t hb hu
  have hD : Tendsto D atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hk₀, .of_forall fun n => hk n⟩)
  have hpos : ∀ᶠ n in atTop, 0 < √(D n) := by
    filter_upwards [hD.eventually_gt_atTop 0] with n hn using Real.sqrt_pos.mpr hn
  simp -zeta only [ho]
  refine ⟨h1, h2, h3, fun A γ hA hγ hγ' => ?_⟩
  intro large
  obtain ⟨h5, h6⟩ := h4 A γ hA hγ hγ'
  have hm : ∀ᶠ n in atTop, large n =
      ((Wide.marks (P n) (t n) (Wide.root (P n)) A γ : Finset ℝ) : Set ℝ) := by
    filter_upwards [hpos] with n hn
    ext r
    exact (Wide.marked_iff (hu n) hn hγ A r).symm
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · filter_upwards [hm] with n hn
    rw [hn]
    exact Finset.finite_toSet _
  · refine h5.congr' ?_
    filter_upwards [hm] with n hn
    rw [hn, ncard_coe_finset]
    rfl
  · refine (h6 ε hε).congr' ?_
    filter_upwards [hm] with n hn
    have e : {r ∈ large n | ε * √(D n) < |jump (t n) r - 4 * √(D n)|} =
        ((Wide.unusual (P n) (t n) (Wide.root (P n)) A γ ε : Finset ℝ) : Set ℝ) := by
      ext r
      rw [hn, Finset.mem_coe, Wide.unusual, Finset.mem_filter, mem_setOf_eq, Finset.mem_coe]
      refine and_congr_right fun _ => ?_
      change _ < |Wide.height (t n) r - 4 * √(D n)| ↔
        Wide.height (t n) r < (4 - ε) * √(D n) ∨ (4 + ε) * √(D n) < Wide.height (t n) r
      rw [lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    rw [e, ncard_coe_finset]
    rfl

end Witsenhausen.Bridge

end
