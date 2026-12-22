/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TracePosterior

@[expose] public section
/- S4.5 with the missing sign condition. Includes a counter-test for
   unrestricted p₀ in the regime used immediately before the lemma. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Wits.Gaussian.Trace
open Packet
set_option maxHeartbeats 1200000

theorem integrate_trace {h : ℝ → ℝ} {c u g p z₀ : ℝ}
    (hc : Continuous h) (hb : 0 ≤ c) (hg : ∀ y, |h y| ≤ 2*|y|+c)
    (ht : ∀ z ∈ Icc (-5:ℝ) z₀,
      barrier (trial g p z₀ z) (-z) ≤ max (u-h (u+z)) 0) :
    lower g p z₀ ≤ R h u := by
  let d := fun z => h (u+z)-u
  have hm : Measurable d := by unfold d; fun_prop
  have hi : Integrable (fun z => (0-d (0+z))^2) noise := by
    simpa [d,noise] using R_integrable hc hb hg u
  have he : R h u = R d 0 := by simp [R,d]
  rw [he,translated 0 hm]
  have hv := translated_int 0 hm hi
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (-5:ℝ) z₀)
    hv (.of_forall (fun z => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (sq_nonneg _))) hv.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [mul_comm,show 0-d z = u-h (u+z) by unfold d;ring]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _ _).le
  have ht' := (ht z hz).trans (max_le (le_abs_self _) (abs_nonneg _))
  simpa only [sq_abs] using! pow_le_pow_left₀ (le_max_right _ _) ht' 2

theorem lemma_S4_5 (p : Parameters) {T : ℝ → ℝ} (hs : Measurable T)
    (hi : Integrable (fun x => T x^2) p.source)
    {g r u : ℝ} (hg : 0 < g) (hl : ∀ x < r, T x ≤ u-g) (hr : ∀ x > r, u ≤ T x) :
    let h := post (p.source.map T)
    let A := Iic r
    (∀ z < 0, barrier (F p.source A T u z) (-z) ≤ max (u-h (u+z)) 0) ∧
    (∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ →
      g*p₀ ≤ U p.source A T u z₀ → lower g p₀ z₀ ≤ R h u) := by
  have ha : p.source (Iic r) ≠ 0 := by
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h
  have hp (z : ℝ) : 0 < prob p.source (Iic r) T u z :=
    div_pos (P_pos ha hb hs _) (phi_pos _ _)
  have hu (z : ℝ) : g*prob p.source (Iic r) T u z ≤ U p.source (Iic r) T u z := by
    have hx := kept_upper ha hs hl (u+z)
    rw [U,mul_comm g]
    exact mul_le_mul_of_nonneg_left (by linarith) (hp z).le
  have hy : ∀ᵐ x ∂ProbabilityTheory.cond p.source (Iic r)ᶜ, u ≤ T x := by
    rw [compl_Iic]
    filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
    exact hr x hx
  have hx : ∀ᵐ x ∂ProbabilityTheory.cond p.source (Iic r), g ≤ u-T x := by
    have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
      with x hxx hne
    linarith [hl x (lt_of_le_of_ne hxx hne)]
  have hpt (z : ℝ) (hz : z < 0) :=
    trace_point measurableSet_Iic ha hb hs hy hz
      (div_nonneg ((mul_pos hg (hp z)).le.trans (hu z)) (add_pos one_pos (hp z)).le)
  refine ⟨hpt,?_⟩
  intro z₀ p₀ _ hz₀ hp₀ h₀
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hi' : Integrable (fun v => v^2) (p.source.map T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable; fun_prop) hs.aemeasurable).mpr hi
  apply integrate_trace (post_cont _) (Real.sqrt_nonneg _) (post_growth hi')
  intro z hz
  have ht := hz.2.trans_lt hz₀
  have hd := h₀.trans (decay ha hb hs hx hg hz.2)
  exact (barrier_mono (neg_pos.mpr ht) (trial_le hp₀ (hp z).le (hu z) hd)).trans (hpt z ht)

theorem unrestricted_parameter_fails {V g u₀ : ℝ} (hg : 4.2 ≤ g)
    (hu : 0 ≤ u₀) (hv : V < 0.32) :
    g*(-2) ≤ u₀ ∧ V < lower g (-2) (-1) :=
  ⟨by linarith,by linarith [negative_parameter g hg]⟩
end Wits.Gaussian.Trace
