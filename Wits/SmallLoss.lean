/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Convergence
public import Wits.SharedObservation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section
/- Compactness of nearly optimal actions via the compact space of receiver
   descriptions. Extract the gap, not the joint laws of arbitrary policies. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 900000

theorem loss_subseq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (f n) μ) (hn : ∀ n x, 0 ≤ f n x)
    (ht : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (k n) x) atTop (𝓝 0) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae (g := (0 : Ω → ℝ)) (f := f) (μ := μ)
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    ?_
  have h := (ENNReal.tendsto_ofReal ht)
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn n _)]
  exact (hi n).aestronglyMeasurable

theorem vanishing_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {b : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hn : ∀ n x, 0 ≤ f n x)
    (hb : Integrable b μ) (hp : ∀ x, 0 ≤ b x)
    (hg : ∀ n, Integrable (g n) μ) (hgn : ∀ n x, 0 ≤ g n x)
    (hu : ∀ n x, f n x ≤ b x+g n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
  let m := fun n x => min (f n x) (b x)
  have hm (n) : AEStronglyMeasurable (m n) μ :=
    ((hf n).aemeasurable.min hb.aemeasurable).aestronglyMeasurable
  have hle (n x) : ‖m n x‖ ≤ b x := by
    simp only [m,Real.norm_eq_abs,abs_of_nonneg (le_min (hn n x) (hp x)),min_le_right]
  have hc : Tendsto (fun n => ∫ x, m n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence b hm hb
      (fun n => .of_forall (hle n)) ?_
    filter_upwards [ht] with x hx
    simpa only [min_eq_left (hp x)] using hx.min (tendsto_const_nhds (x := b x))
  have hz := hc.add hl
  rw [zero_add] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => integral_nonneg (hn n)) ?_
  intro n
  have hi := hb.mono' (hm n) (.of_forall (hle n))
  change (∫ x, f n x ∂μ) ≤ (∫ x, m n x ∂μ) + ∫ x, g n x ∂μ
  rw [← integral_add hi (hg n)]
  refine integral_mono_of_nonneg (.of_forall (hn n)) (hi.add (hg n)) ?_
  filter_upwards with x
  unfold m
  rcases le_total (f n x) (b x) with h|h
  · rw [min_eq_left h];exact le_add_of_nonneg_right (hgn n x)
  · rw [min_eq_right h];exact hu n x

namespace Parameters
variable (p : Parameters)

theorem gap_nonneg (s : Bits) (x v : ℝ) : 0 ≤ p.gap s x v :=
  sub_nonneg.mpr ((p.signal_last s x).1 v)

theorem row_loss {s : Bits} {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (hs : p.d s = post (p.source.map S)) :
    Integrable (fun x => p.gap s x (S x)) p.source ∧
    (∫ x, p.gap s x (S x) ∂p.source) =
       p.cost S (p.d s)-p.cost (p.T s) (p.d s) ∧
    p.optimum ≤ p.cost (p.T s) (p.d s) ∧
    p.cost (p.T s) (p.d s) ≤ p.cost S (p.d s) ∧ p.cost S (p.d s) ≤ p.cost S h := by
  have hi : Admissible p.source S (p.d s) := hs.symm ▸ fitted_admissible p.source_moment.1 ha
  have hj := (p.decoded s).1
  have he : (∫ x, p.gap s x (S x) ∂p.source) =
      p.cost S (p.d s)-p.cost (p.T s) (p.d s) := by
    rw [cost,J_row hi,J_row hj,← integral_sub (row_int hi _) (row_int hj _)]
    rfl
  refine ⟨(row_int hi _).sub (row_int hj _),he,(p.decoded s).2.2,
    sub_nonneg.mp (he ▸ integral_nonneg (μ := p.source)
      (f := fun x => p.gap s x (S x)) (fun x => p.gap_nonneg _ _ _)),?_⟩
  rw [hs]
  exact refit p.source_moment.1 ha _

theorem optimal_receiver {r : Bits} (ho : p.cost (p.T r) (p.d r) = p.optimum) :
    p.d r = post (p.source.map (p.T r)) := by
  have ha := (p.decoded r).1
  letI : IsProbabilityMeasure (p.source.map (p.T r)) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  apply (Continuous.ae_eq_iff_eq volume (trial_cont p.σ (profile r)) (post_cont _)).mp
  apply (refit_eq p.source_moment.1 ha (p.k^2)).mp
  exact le_antisymm (ho.le.trans (cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha)))
    (refit p.source_moment.1 ha _)

theorem near_actions {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {S : ℕ → ℝ → ℝ}
    (hg : ∀ᵐ x ∂p.source, Tendsto (fun n => p.gap (s n) x (S n x)) atTop (𝓝 0)) :
    ∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x)) := by
  have hn := (ties_countable p.Kpos (R (p.d r))).measure_zero p.source
  have h0 : ∀ᵐ x ∂p.source, ¬ ∃ a b, Opt (p.k^2) (R (p.d r)) x a ∧
      Opt (p.k^2) (R (p.d r)) x b ∧ a < b :=
    ae_iff.mpr (by simpa only [not_not] using hn)
  filter_upwards [hg,h0] with x hx htie
  obtain ⟨M,hM⟩ := hx.bddAbove_range
  have hbound (n) : |S n x| ≤ 2*|x|+Real.sqrt (p.D^2+M/p.k^2) := by
    have hm : p.gap (s n) x (S n x) ≤ M := hM (mem_range_self _)
    have hp := p.Kpos
    have hm' : 0 ≤ M := (p.gap_nonneg _ _ _).trans hm
    apply growth hp (R_nn (p.d (s n)) _) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),← add_assoc,mul_add,mul_div_cancel₀ _ hp.ne']
    have hr : p.family.leastRow (profile (s n)) x ≤ p.k^2*(x^2+p.D^2) :=
      p.family.at_signal _ _
    unfold gap at hm
    linarith only [hm,hr]
  refine p.limit_of_gap ht hbound hx ?_
  intro w hw
  have hv := p.signal_last r x
  exact le_antisymm (hv.2 _ hw) (not_lt.mp (fun hl => htie ⟨w,p.T r x,hw,hv.1,hl⟩))
end Parameters
end Wits.Gaussian
