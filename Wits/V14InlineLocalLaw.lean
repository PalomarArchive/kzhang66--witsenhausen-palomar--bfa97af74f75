/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Inline569Stationary
public import Wits.V14InlineAnalytic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Line 595. Pointwise agreement, agreement of entire receivers, and
    equality of signal laws are separate questions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.LocalLaw
open Parameters V11 Inline569
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
variable {p : Parameters} {S T : ℝ → ℝ} {a : ℝ}

/-- Reflect just the portion of the centred Gaussian within (-a,a). -/
def turn (a x : ℝ) : ℝ := if |x| < a then -x else x

theorem turn_preserves (p : Parameters) (a : ℝ) :
    MeasurePreserving (turn a) p.source p.source := by
  let D := {x : ℝ | |x| < a}
  have hd : MeasurableSet D := measurableSet_lt (continuous_id.abs.measurable) measurable_const
  have ht : Measurable (turn a) := Measurable.ite hd measurable_neg measurable_id
  have hn : MeasurePreserving (fun x : ℝ => -x) p.source p.source := by
    refine ⟨measurable_neg, ?_⟩
    unfold source
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := ⟨p.σ^2,sq_nonneg _⟩) (-1))
  refine ⟨ht,Measure.ext fun U hu => ?_⟩
  have h₁ : (turn a ⁻¹' U) ∩ D = (fun x : ℝ => -x) ⁻¹' (U ∩ D) := by
    ext x
    simp only [D,mem_inter_iff,mem_preimage,mem_setOf_eq,turn,abs_neg]
    by_cases hx : |x| < a <;> simp [hx]
  have h₂ : (turn a ⁻¹' U) \ D = U \ D := by
    ext x
    simp only [D,mem_diff,mem_preimage,mem_setOf_eq,turn]
    by_cases hx : |x| < a <;> simp [hx]
  rw [Measure.map_apply ht hu,← measure_inter_add_diff (turn a ⁻¹' U) hd,h₁,h₂,
    hn.measure_preimage (hu.inter hd).nullMeasurableSet,measure_inter_add_diff U hd]

/-- A strictly increasing original signal can be altered on a positive-mass
    interval with no change at any receiver argument. The altered signal need
    not be monotone. No global optimality is assumed. -/
theorem unchanged_everywhere (ha : 0 < a) (h : Signal p T) (ht : StrictMono T) :
    ∃ S : ℝ → ℝ, Signal p S ∧
      (∀ x, a ≤ |x| → S x = T x) ∧
      (∀ x ∈ Ioo 0 a, S x < T x) ∧
      0 < p.source {x | S x ≠ T x} ∧
      ¬ Monotone S ∧
      p.source.map S = p.source.map T ∧
      Admissible p.source T (p.fit T) ∧ Admissible p.source S (p.fit S) ∧
      ∀ y, p.fit S y = p.fit T y := by
  let S := T ∘ turn a
  have hp := turn_preserves p a
  have hs : Signal p S :=
    ⟨h.1.comp hp.measurable,
     (hp.integrable_comp h.2.aestronglyMeasurable).mpr h.2⟩
  have law : p.source.map S = p.source.map T := by
    rw [show S = T ∘ turn a by rfl,← Measure.map_map h.1 hp.measurable,hp.map_eq]
  have diff (x : ℝ) (hx : x ∈ Ioo 0 a) : S x < T x := by
    apply ht
    rw [turn,if_pos ((abs_of_pos hx.1).trans_lt hx.2)]
    linarith [hx.1]
  refine ⟨S,hs,?_,diff,?_,?_,law,fit_ok h,fit_ok hs,fun y =>
    congrFun ((fit_iff_law p hs.1 h.1).mpr law) y⟩
  · intro x hx
    simp [S,turn,not_lt.mpr hx]
  · have hi : 0 < p.source (Ioo 0 a) := by
      apply pos_iff_ne_zero.mpr
      intro hz
      have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
      rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz'
      linarith
    exact hi.trans_le (measure_mono fun x hx => (diff x hx).ne)
  intro hm
  have hu := hm (show (0:ℝ) ≤ a/2 by linarith)
  have hn : S (a/2) < S 0 := by
    apply ht
    simp only [turn,abs_zero,if_pos ha,neg_zero]
    rw [if_pos (show |a/2| < a by rw [abs_of_pos (by linarith : (0:ℝ)<a/2)];linarith)]
    linarith
  exact (not_le.mpr hn) hu

/-- The counterexample works on an analytic stationary branch which is
    pointwise optimal against its own fitted receiver. -/
theorem stationary_unchanged (p : Parameters) (hk : p.k = 1/2) (hs : p.σ = 2)
    {a : ℝ} (ha : 0 < a) :
    let T := fun x : ℝ => (1/2:ℝ)*x
    p.fit T = T ∧
    (∀ x, HasDerivAt T (1/2) x ∧ Opt (p.k^2) (R (p.fit T)) x (T x) ∧
      2*p.k^2*(T x-x)+deriv (R (p.fit T)) (T x) = 0) ∧
    ∃ S : ℝ → ℝ, (∀ x, a ≤ |x| → S x = T x) ∧
      0 < p.source {x | S x ≠ T x} ∧ ¬ Monotone S ∧
      Admissible p.source T (p.fit T) ∧ Admissible p.source S (p.fit S) ∧
      ∀ y, p.fit S y = p.fit T y := by
  let T := fun x : ℝ => (1/2:ℝ)*x
  obtain ⟨he,hd,_,_,_,_,_,_,_,haT,_⟩ := stationary_change p hk hs ha
  have hm : StrictMono T := by
    intro x y h
    exact mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨S,_,hext,_,hpos,hn,_,ht,hs',hf⟩ := unchanged_everywhere ha (signal_sq haT) hm
  exact ⟨he,hd,S,hext,hpos,hn,ht,hs',hf⟩

/-- Even if the law changes, an individual reading may remain unchanged. -/
theorem changed_law_same_zero (p : Parameters) {a : ℝ} (ha : 0 < a) :
    ∃ S : ℝ → ℝ, Continuous S ∧ StrictMono S ∧
    (∀ x, a ≤ |x| → S x = x) ∧ 0 < p.source {x | S x ≠ x} ∧
    p.source.map S ≠ p.source.map id ∧ p.fit S 0 = p.fit id 0 ∧
    (∀ μ : Measure ℝ, NullSingletonClass μ → ∀ᵐ y ∂μ, p.fit S y ≠ p.fit id y) := by
  obtain ⟨S,hc,hm,_,ho,hp,_,_,he,_⟩ := identity_change_isolated p ha
  have hn : p.fit S ≠ p.fit id := monotone_fit_ne hm.monotone monotone_id hp
  exact ⟨S,hc,hm,ho,hp,mt (fit_iff_law p hc.measurable measurable_id).mpr hn,he,
    fun μ _ => unequal_ae hc.measurable measurable_id hn μ⟩
end Wits.Gaussian.V14.LocalLaw
