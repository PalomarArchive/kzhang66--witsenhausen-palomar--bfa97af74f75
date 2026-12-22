module

public import Bridge.Model
public import Wits.Branch
public import Wits.V14InlineAnalytic
public import Wits.V14InlineLocalLaw

@[expose] public section

/-! Section 2. Compactness, the geometry of branches, and fitted receivers. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian

theorem compactness (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∃ s h, Admissible σ s h ∧ cost k σ s h = optimalCost k σ) ∧
    ∀ s h : ℕ → ℝ → ℝ, (∀ n, Admissible σ (s n) (h n)) →
      Tendsto (fun n => cost k σ (s n) (h n)) atTop (𝓝 (optimalCost k σ)) →
      ∃ (j : ℕ → ℕ) (t : ℝ → ℝ), StrictMono j ∧
        Admissible σ t (fittedReceiver σ t) ∧
        cost k σ t (fittedReceiver σ t) = optimalCost k σ ∧
        Tendsto (fun n => actionDist σ (s (j n)) (h (j n)) t (fittedReceiver σ t))
          atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n => observationDensity σ (s (j n)))
          (observationDensity σ t) atTop ∧
        TendstoLocallyUniformly (fun n => deriv (observationDensity σ (s (j n))))
          (deriv (observationDensity σ t)) atTop ∧
        TendstoLocallyUniformly (fun n => fittedReceiver σ (s (j n)))
          (fittedReceiver σ t) atTop ∧
        TendstoLocallyUniformly (fun n => deriv (fittedReceiver σ (s (j n))))
          (deriv (fittedReceiver σ t)) atTop ∧
        (∀ n, ContDiff ℝ 2 (risk (fittedReceiver σ (s (j n))))) ∧
        ContDiff ℝ 2 (risk (fittedReceiver σ t)) ∧
        (∀ i ≤ 2, TendstoLocallyUniformly
          (fun n => deriv^[i] (risk (fittedReceiver σ (s (j n)))))
          (deriv^[i] (risk (fittedReceiver σ t))) atTop) ∧
        TendstoLocallyUniformly (fun n => minCost k (fittedReceiver σ (s (j n))))
          (minCost k (fittedReceiver σ t)) atTop ∧
        TendstoLocallyUniformly
          (fun n (z : ℝ × ℝ) => excess k (fittedReceiver σ (s (j n))) z.1 z.2)
          (fun z => excess k (fittedReceiver σ t) z.1 z.2) atTop := by
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  obtain ⟨⟨S, h, ha, ho⟩, hc⟩ := p.lemma_2_1
  refine ⟨⟨S, h, (admissible_iff p).mpr ha, ho.trans (optimal_eq p).symm⟩, ?_⟩
  intro s h hs hl
  have hs' (n) := (admissible_iff p).mp (hs n)
  rw [show optimalCost k σ = p.optimum from optimal_eq p] at hl ⊢
  obtain ⟨j, T, hj, hT, hT', hm, h1, h2, h3, h4, h5, h6, h7⟩ := hc s h hs' hl
  refine ⟨j, T, hj, (admissible_iff p).mpr hT, hT', dist_tendsto p (fun n => hs' (j n)) hT hm,
    locally_uniform h1, locally_uniform h2, locally_uniform h3, locally_uniform h4,
    fun n => smooth_two (h5.1 n), smooth_two h5.2.1, ?_, locally_uniform h6,
    locally_uniform_two h7⟩
  intro i hi
  interval_cases i
  · exact locally_uniform h5.2.2.1
  · exact locally_uniform h5.2.2.2.1
  · exact locally_uniform h5.2.2.2.2

theorem support_iff {μ : Measure ℝ} {v : ℝ} : v ∈ μ.support ↔ Wits.Dual.supports μ v := by
  rw [Measure.support_eq_forall_isOpen]
  constructor
  · intro h U hU hv
    exact (h U hv hU).ne'
  · intro h U hv hU
    exact pos_iff_ne_zero.mpr (h U hU hv)

theorem branch_geometry (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (t : ℝ → ℝ)
    (ht : t ∈ optimalSignals k σ) :
    let h := fittedReceiver σ t
    ∫ x, t x ∂source σ = 0 ∧ √(∫ x, t x ^ 2 ∂source σ) ≤ 2 * σ ∧
    (∀ x, |t x| ≤ 2 * |x| + 2 * σ) ∧
    StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto t atBot atBot ∧
    (∀ a b : ℝ, ∃ E : Set ℝ, E.Finite ∧
      ∀ x ∈ Icc a b, x ∉ E → AnalyticAt ℝ t x ∧ 0 < deriv t x) ∧
    (∀ x, HasDerivWithinAt (conjugate k h) (t x) (Ioi x) x) ∧
    (∀ v ∈ ((source σ).map t).support, envelope k h v = rowPotential k h v) ∧
    ∀ c, ∀ v ∈ Icc (leftValue t c) (t c),
      (∃ θ ∈ Icc (0 : ℝ) 1, v = (1 - θ) * leftValue t c + θ * t c ∧
        envelope k h v =
          (1 - θ) * rowPotential k h (leftValue t c) + θ * rowPotential k h (t c)) ∧
      excess k h c v = rowPotential k h v - envelope k h v := by
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p] at ht
  obtain ⟨ha, ho, hr⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := p.lemma_2_2 ha ho hr
  have e : (∫ u, u ^ 2 ∂p.source.map t) = ∫ x, t x ^ 2 ∂p.source :=
    integral_map ha.sig.aemeasurable (by fun_prop)
  rw [e] at h2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun v hv => h9 v (support_iff.mp hv), h10⟩

theorem receivers_separate (σ : ℝ) (hσ : 0 < σ) (s t : ℝ → ℝ) (hs : Measurable s)
    (ht : Measurable t) (hs' : Integrable (fun x => s x ^ 2) (source σ))
    (ht' : Integrable (fun x => t x ^ 2) (source σ))
    (hlaw : (source σ).map s ≠ (source σ).map t) :
    DiscreteTopology {y | fittedReceiver σ s y = fittedReceiver σ t y} ∧
    (∀ K : Set ℝ, IsCompact K →
      {y ∈ K | fittedReceiver σ s y = fittedReceiver σ t y}.Finite) ∧
    ∀ μ : Measure ℝ, NullSingletonClass μ → ∀ᵐ y ∂μ, fittedReceiver σ s y ≠ fittedReceiver σ t y := by
  let p : Parameters := ⟨1, σ, one_pos, hσ, fun _ => 0⟩
  exact V14.Inline569.change_of_law (p := p) ⟨hs, hs'⟩ ⟨ht, ht'⟩ hlaw

theorem receivers_may_agree_at_zero (σ : ℝ) (hσ : 0 < σ) (a : ℝ) (ha : 0 < a) :
    ∃ s : ℝ → ℝ, Continuous s ∧ StrictMono s ∧ (∀ x, a ≤ |x| → s x = x) ∧
      0 < source σ {x | s x ≠ x} ∧ (source σ).map s ≠ (source σ).map id ∧
      fittedReceiver σ s 0 = fittedReceiver σ id 0 ∧
      ∀ μ : Measure ℝ, NullSingletonClass μ →
        ∀ᵐ y ∂μ, fittedReceiver σ s y ≠ fittedReceiver σ id y := by
  exact V14.LocalLaw.changed_law_same_zero ⟨1, σ, one_pos, hσ, fun _ => 0⟩ ha

end Witsenhausen.Bridge

end
