module

public import Bridge.Structure
public import Wits.FineTheorem
public import Wits.BoxConclusions
public import Wits.GainSelection
public import Wits.CurveTheorem
public import Wits.V14Theorem54
public import Wits.V14SharpUpper

@[expose] public section

/-! Section 5. The cost of implementing the first control law. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian

variable (p : Parameters)

theorem levelCost_eq (N : ℕ) : levelCost p.k p.σ N = p.JN N := by
  unfold levelCost Parameters.JN
  simp only [admissible_iff p]
  rfl

theorem gainCost_eq (L : ℝ) : gainCost p.k p.σ L = Gain.best p L := by
  unfold gainCost Gain.best Gain.costs
  simp only [admissible_iff p]
  rfl

theorem levelCoeff_eq (t : ℝ → ℝ) : levelCoeff p.k p.σ t = Fine.A p t := rfl

theorem gainCoeff_eq (t : ℝ → ℝ) : gainCoeff p.k p.σ t = Gain.coeff p t := rfl

theorem cellDensity_eq (t : ℝ → ℝ) : cellDensity p.σ t = Fine.mass p t := rfl

theorem cutDensity_eq (t : ℝ → ℝ) : cutDensity p.k p.σ t = V13.Design.Mesh.weight p t := rfl

theorem cutMass_eq (t : ℝ → ℝ) : cutMass p.k p.σ t = V13.Design.Mesh.massW p t := rfl

theorem affineOff_iff (C : Finset ℝ) (s : ℝ → ℝ) : AffineOff C s ↔ V14.affineAway s C := by
  unfold AffineOff V14.affineAway V14.inside
  simp only [Finset.filter_eq_empty_iff, mem_Ioo]

theorem affineCost_eq (Q : (ℝ → ℝ) → Prop) (m : ℕ) :
    affineCost p.k p.σ Q m = V14.affValue p Q m := by
  unfold affineCost V14.affValue V14.affineCosts
  simp only [admissible_iff p, affineOff_iff]
  rfl

theorem finite_levels (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∀ N : ℕ, 1 ≤ N →
      2 * gaussianPDFReal 0 1 1 / (3 * (1 + (13 + 144 * σ ^ 2) / k ^ 2)) *
          (k ^ 2 * σ ^ 2 / N ^ 2) ≤ levelCost k σ N - optimalCost k σ ∧
      levelCost k σ N - optimalCost k σ < 96 * k ^ 2 * σ ^ 2 / N ^ 2) ∧
    (∀ t ∈ optimalSignals k σ, Integrable (cellDensity σ t) ∧ 0 < ∫ x, cellDensity σ t x) ∧
    ∃ A₀ : ℝ, 0 < A₀ ∧ IsLeast (levelCoeff k σ '' optimalSignals k σ) A₀ ∧
      Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (levelCost k σ N - optimalCost k σ))
        atTop (𝓝 A₀) ∧
      (∀ (N : ℕ → ℕ) (s h : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
        (∀ n, Admissible σ (s n) (h n)) → (∀ n, HasLevels (N n) (s n)) →
        Tendsto N atTop atTop →
        Tendsto (fun n => (N n : ℝ) ^ 2 * (cost k σ (s n) (h n) - levelCost k σ (N n)))
          atTop (𝓝 0) →
        MemLp u 2 (source σ) →
        Tendsto (fun n => ∫ x, (s n x - u x) ^ 2 ∂source σ) atTop (𝓝 0) →
        ∃ t ∈ optimalSignals k σ, u =ᵐ[source σ] t ∧ levelCoeff k σ t = A₀) ∧
      ∀ t ∈ optimalSignals k σ, ∀ N : ℕ → ℕ, Tendsto N atTop atTop → (∀ n, 0 < N n) →
        ∃ s : ℕ → ℝ → ℝ, (∀ n, Admissible σ (s n) (fittedReceiver σ t) ∧
          HasLevels (N n) (s n) ∧ Monotone (s n)) ∧
          Tendsto (fun n => (N n : ℝ) ^ 2 *
            (cost k σ (s n) (fittedReceiver σ t) - optimalCost k σ))
            atTop (𝓝 (levelCoeff k σ t)) ∧
          ∀ a b, Tendsto (fun n => ((s n '' Ioc a b).ncard : ℝ) / N n) atTop
            (𝓝 ((∫ x in Ioc a b, cellDensity σ t x) / ∫ x, cellDensity σ t x)) := by
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p,
    show optimalCost k σ = p.optimum from optimal_eq p]
  simp only [show ∀ N, levelCost k σ N = p.JN N from levelCost_eq p,
    show ∀ s h, Witsenhausen.Admissible σ s h ↔ Wits.Gaussian.Admissible p.source s h from
      fun s h => admissible_iff p]
  obtain ⟨h1, h2, h3, ⟨t, ht, he⟩, h5, h6, h7⟩ := Fine.theorem_5_1 p
  refine ⟨h1, h2, Fine.Astar p, h5, ⟨⟨t, ht, he⟩, ?_⟩, h3, h6, h7⟩
  rintro _ ⟨u, hu, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  have := (h2 v hv).2
  unfold Fine.A
  positivity

theorem gain_constraint (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∃ B₀ : ℝ, IsLeast (gainCoeff k σ '' optimalSignals k σ) B₀ ∧
      Tendsto (fun L : ℝ => L * (gainCost k σ L - optimalCost k σ)) atTop (𝓝 B₀) ∧
      (0 < B₀ ↔ ∀ t ∈ optimalSignals k σ, ∃ x, 0 < jump t x) ∧
      ∀ (L : ℕ → ℝ) (s h : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
        (∀ n, Admissible σ (s n) (h n)) → (∀ n, HasGain (L n) (s n)) → (∀ n, 0 ≤ L n) →
        Tendsto L atTop atTop →
        Tendsto (fun n => L n * (cost k σ (s n) (h n) - gainCost k σ (L n))) atTop (𝓝 0) →
        MemLp u 2 (source σ) →
        Tendsto (fun n => ∫ x, (s n x - u x) ^ 2 ∂source σ) atTop (𝓝 0) →
        ∃ t ∈ optimalSignals k σ, u =ᵐ[source σ] t ∧ gainCoeff k σ t = B₀) ∧
    (k ∈ Icc 0.1998 0.2002 → σ ∈ Icc 4.998 5.002 → ∀ L : ℝ, 0 ≤ L →
      min 0.002 (0.017 / (1 + L)) ≤ gainCost k σ L - optimalCost k σ) := by
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p,
    show optimalCost k σ = p.optimum from optimal_eq p]
  simp only [show ∀ L, gainCost k σ L = Gain.best p L from gainCost_eq p,
    show ∀ s h, Witsenhausen.Admissible σ s h ↔ Wits.Gaussian.Admissible p.source s h from
      fun s h => admissible_iff p]
  obtain ⟨h1, ⟨t, ht, he⟩, h3, h4⟩ := TableBound.theorem_5_3 p
  refine ⟨⟨Gain.Bstar p, ⟨⟨t, ht, he⟩, ?_⟩, h1, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact Gain.coeff_nn hv
  · rw [h3]
    refine forall₂_congr fun u _ => ?_
    exact exists_congr fun x => sub_pos.symm
  · intro L s h u ha hg hl hL hc hu hs
    exact Gain.selection ha hg hl hL hc hu hs
  · exact fun hk' hσ' L hL => h4 hk'.1 hk'.2 hσ'.1 hσ'.2 L hL

theorem affine_projection (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (a b : ℝ) (hab : a < b)
    (t : ℝ → ℝ) (ht : Measurable t) (ht₂ : Integrable (fun x => t x ^ 2) (source σ))
    (ht₃ : ContDiffOn ℝ 3 t (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < derivWithin t (Icc a b) x)
    (hstat : ∀ x ∈ Icc a b,
      2 * k ^ 2 * (t x - x) + deriv (risk (fittedReceiver σ t)) (t x) = 0)
    (ρ : ℝ → ℝ) (hρ : ∀ x ∈ Icc a b, 0 < ρ x) (hρ' : ContinuousOn ρ (Icc a b))
    (hρ₁ : ∫ x in Icc a b, ρ x = 1) :
    let w : ℝ → ℝ := fun x => k ^ 2 * sourceDensity σ x / derivWithin t (Icc a b) x
    (∀ m : ℕ, 0 < m → ∃ e, EqualMassPartition a b ρ m e ∧
      ∃! p, IsAffineProjection a b w t m e p) ∧
    ∀ (m : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (p : ℕ → ℝ → ℝ), Tendsto m atTop atTop →
      (∀ n, 0 < m n) → (∀ n, EqualMassPartition a b ρ (m n) (e n)) →
      (∀ n, IsAffineProjection a b w t (m n) (e n) (p n)) →
      (∀ n, Admissible σ (p n) (fittedReceiver σ t) ∧
        Admissible σ (p n) (fittedReceiver σ (p n))) ∧
      (∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |p n x - t x| ≤ C / (m n : ℝ) ^ 2) ∧
      Tendsto (fun n => (m n : ℝ) ^ 4 *
          (cost k σ (p n) (fittedReceiver σ (p n)) - cost k σ t (fittedReceiver σ t)))
        atTop (𝓝 ((∫ x in Icc a b,
          w x * iteratedDerivWithin 2 t (Icc a b) x ^ 2 / ρ x ^ 4) / 720)) ∧
      ∃ C ≥ 0, ∀ᶠ n in atTop,
        0 ≤ cost k σ (p n) (fittedReceiver σ t) - cost k σ (p n) (fittedReceiver σ (p n)) ∧
        cost k σ (p n) (fittedReceiver σ t) - cost k σ (p n) (fittedReceiver σ (p n)) ≤
          C / (m n : ℝ) ^ 8 := by
  intro w
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set d := derivWithin t (Icc a b) with hd
  have c1 : ContDiffOn ℝ 2 d (Icc a b) := ht₃.derivWithin hu (by norm_num)
  have c2 : ContDiffOn ℝ 1 (derivWithin d (Icc a b)) (Icc a b) := c1.derivWithin hu (by norm_num)
  have c3 : ContDiffOn ℝ 0 (derivWithin (derivWithin d (Icc a b)) (Icc a b)) (Icc a b) :=
    c2.derivWithin hu (by norm_num)
  let H : Spline.Branch p a b :=
    { T := t
      d := d
      q := derivWithin d (Icc a b)
      j := derivWithin (derivWithin d (Icc a b)) (Icc a b)
      ρ := ρ
      ab := hab
      meas := ht
      moment := ht₂
      first := fun x hx => (ht₃.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      second := fun x hx => (c1.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      third := fun x hx => (c2.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      last := c3.continuousOn
      positive := hpos
      stat := hstat
      dens_pos := hρ
      dens_cont := hρ'
      prob := hρ₁ }
  obtain ⟨h1, h2⟩ := Spline.Branch.proposition_5_4 H
  refine ⟨fun m hm => ?_, fun m e q hm hm' he hq => ?_⟩
  · obtain ⟨M, hg, hP⟩ := h1 m hm
    exact ⟨M.edge, ⟨M.left, M.right, M.inc, hg⟩, hP⟩
  · obtain ⟨h3, h4, h5, h6⟩ := h2 m
      (fun n => ⟨e n, hm' n, (he n).left, (he n).right, (he n).increasing⟩) q hm
      (fun n => (he n).mass) hq
    refine ⟨fun n => ⟨(admissible_iff p).mpr (h3 n).1, (admissible_iff p).mpr (h3 n).2⟩, h4, ?_, h6⟩
    have e2 : ∫ x in Icc a b, w x * iteratedDerivWithin 2 t (Icc a b) x ^ 2 / ρ x ^ 4 =
        ∫ x in Icc a b, H.w x * H.q x ^ 2 / H.ρ x ^ 4 := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have e3 : iteratedDerivWithin 2 t (Icc a b) x = derivWithin d (Icc a b) x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
          iteratedDerivWithin_one]
      change w x * _ ^ 2 / _ = w x * derivWithin d (Icc a b) x ^ 2 / ρ x ^ 4
      rw [e3]
    rw [e2]
    exact h5

theorem affine_pieces (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    (∀ t ∈ optimalSignals k σ, Integrable (cutDensity k σ t)) ∧
    ∃ W₀ : ℝ, IsLeast (cutMass k σ '' optimalSignals k σ) W₀ ∧
      Tendsto (fun m : ℕ => (m : ℝ) ^ 4 *
        (affineCost k σ (fun _ => True) m - optimalCost k σ)) atTop (𝓝 (W₀ ^ 5 / 720)) ∧
      Tendsto (fun m : ℕ => (m : ℝ) ^ 4 *
        (affineCost k σ Monotone m - optimalCost k σ)) atTop (𝓝 (W₀ ^ 5 / 720)) ∧
      (0 < W₀ ↔ ¬ ∃ (u v : ℝ) (h : ℝ → ℝ), Admissible σ (fun x => u + v * x) h ∧
        cost k σ (fun x => u + v * x) h = optimalCost k σ) ∧
      ∀ (m : ℕ → ℕ) (s h : ℕ → ℝ → ℝ) (C : ℕ → Finset ℝ) (u : ℝ → ℝ),
        (∀ n, Admissible σ (s n) (h n)) → Tendsto m atTop atTop →
        (∀ᶠ n in atTop, AffineOff (C n) (s n) ∧ (C n).card < m n) →
        MemLp u 2 (source σ) →
        Tendsto (fun n => ∫ x, (s n x - u x) ^ 2 ∂source σ) atTop (𝓝 0) →
        Tendsto (fun n => (m n : ℝ) ^ 4 *
          (cost k σ (s n) (h n) - affineCost k σ (fun _ => True) (m n))) atTop (𝓝 0) →
        ∃ t ∈ optimalSignals k σ, u =ᵐ[source σ] t ∧ cutMass k σ t = W₀ ∧
          (0 < W₀ → ∀ I : Set ℝ, OrdConnected I →
            Tendsto (fun n => ((↑(C n) ∩ I : Set ℝ).ncard : ℝ) / m n) atTop
              (𝓝 ((∫ x in I, cutDensity k σ t x) / W₀))) := by
  let p : Parameters := ⟨k, σ, hk, hσ, fun _ => 0⟩
  rw [show optimalSignals k σ = p.canonical from signals_eq p,
    show optimalCost k σ = p.optimum from optimal_eq p]
  simp only [show ∀ Q m, affineCost k σ Q m = V14.affValue p Q m from affineCost_eq p,
    show ∀ s h, Witsenhausen.Admissible σ s h ↔ Wits.Gaussian.Admissible p.source s h from
      fun s h => admissible_iff p, affineOff_iff]
  obtain ⟨t, ht, hl, h1, h2, h3, h4⟩ := V14.theorem_5_4 p
  refine ⟨fun u hu => (V14.upper_design p u hu).1, V13.Design.Mesh.massW p t, hl, h1, h2, ?_, ?_⟩
  · have h0 : 0 ≤ V13.Design.Mesh.massW p t := V14.W_nonneg ht
    have h5 : 0 < V13.Design.Mesh.massW p t ↔ 0 < V13.Design.Mesh.massW p t ^ 5 / 720 := by
      constructor
      · intro h
        positivity
      · intro h
        rcases h0.eq_or_lt with h' | h'
        · rw [← h'] at h
          norm_num at h
        · exact h'
    rw [h5, h3]
    rfl
  · intro m s h C u ha hm hC hu hs hc
    obtain ⟨v, hv, h5, h6, h7⟩ := h4 m s h C u ha hm hC hu hs hc
    refine ⟨v, hv, h5, h6, fun hw I hI => ?_⟩
    have h8 := h7 (h6.symm ▸ hw) I hI
    rw [h6] at h8
    refine h8.congr fun n => ?_
    unfold V14.cutShare V14.inRegion
    rw [← ncard_coe_finset, Finset.coe_filter]
    rfl

end Witsenhausen.Bridge

end
