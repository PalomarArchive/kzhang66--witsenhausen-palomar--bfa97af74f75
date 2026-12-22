/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
def benefit (μ : Measure ℝ) (S : ℝ → ℝ) := diffSq S id (fitLaw μ S)
def paid (μ : Measure ℝ) (S : ℝ → ℝ) := squareErr S (fitLaw μ S)

theorem paid_int (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    Integrable (paid μ S) (μ.prod noise) := (hs.posterior.adm hs hx).est

omit [IsProbabilityMeasure μ] in
theorem paid_amount (μ : Measure ℝ) (S : ℝ → ℝ) :
    (∫ w, paid μ S w ∂μ.prod noise) = error μ S := by simp [error,J,paid]

theorem keep : Moderate id := by
  have h := linear_moderate (c := 1) (by norm_num)
  simp only [one_mul] at h
  exact h

theorem benefit_int (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    Integrable (benefit μ S) (μ.prod noise) :=
  diffSq_int (keep.adm hs hx) (hs.posterior.adm hs hx)

theorem benefit_amount (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    (∫ w, benefit μ S w ∂μ.prod noise) = 1 - error μ S := by
  have he : R id = fun _ => 1 := by
    funext x
    have h := R_linear 1 x
    simp only [one_mul] at h
    refine Eq.trans h ?_
    norm_num
  unfold benefit fitLaw
  rw [shared_projection hx (keep.adm hs hx) 0,J_row (keep.adm hs hx)]
  simp [error,fitLaw,row,he]

theorem lim_lower {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hi : ∀ n, Integrable (f n) ν) (hg : Integrable g ν)
    (hn : ∀ n x, 0 ≤ f n x) (hp : ∀ x, 0 ≤ g x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {c : ℝ}
    (hc : c < ∫ x, g x ∂ν) : ∀ᶠ n in atTop, c < ∫ x, f n x ∂ν := by
  have him (n) : Integrable (fun x => min (f n x) (g x)) ν := by
    refine hg.mono' (((hi n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn n x) (hp x))]
    exact min_le_right _ _
  have ht : Tendsto (fun n => ∫ x, min (f n x) (g x) ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (him n).aestronglyMeasurable) hg ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn n x) (hp x))]
      exact min_le_right _ _
    filter_upwards [hl] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with n hn'
  exact lt_of_lt_of_le hn' (integral_mono (him n) (hi n) (fun _ => min_le_left _ _))

theorem Rare.continuity (he : Rare μ S E L) (hx : Integrable (fun x => x^2) μ)
    (hs : Finite μ S) (u : ℕ → ℝ) :
    Tendsto (fun n => error μ (put S (E n) (u n))) atTop (𝓝 (error μ S)) := by
  let V := fun n => put S (E n) (u n)
  have hv (n) : Finite μ (V n) := put_finite hs (he.meas n) _
  have hm : ∀ᵐ w ∂μ.prod noise, ∀ᶠ n in atTop, V n w.1 = S w.1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (he.gone.mono fun _ h => h.mono fun n hh => put_out (S := S) (v := u n) hh)
  have h1 : ∀ᵐ w ∂μ.prod noise,
      Tendsto (fun n => paid μ (V n) w) atTop (𝓝 (paid μ S w)) := by
    filter_upwards [hm] with w hw
    apply ((he.refitted hs u (S w.1+w.2)).const_sub (S w.1)).pow 2 |>.congr'
    filter_upwards [hw] with n hn
    simp only [paid,squareErr,hn]
    rfl
  have h2 : ∀ᵐ w ∂μ.prod noise,
      Tendsto (fun n => benefit μ (V n) w) atTop (𝓝 (benefit μ S w)) := by
    filter_upwards [hm] with w hw
    apply ((he.refitted hs u (S w.1+w.2)).const_sub (S w.1+w.2)).pow 2 |>.congr'
    filter_upwards [hw] with n hn
    simp only [benefit,diffSq,executed,id_eq,hn]
    rfl
  apply tendsto_order.2
  constructor
  · intro a ha
    rw [← paid_amount] at ha
    have hl := lim_lower (fun n => paid_int hx (hv n)) (paid_int hx hs)
      (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _) h1 ha
    simp_rw [paid_amount] at hl
    exact hl
  intro b hb
  have hc : 1-b < ∫ w, benefit μ S w ∂μ.prod noise := by
    rw [benefit_amount hx hs]
    linarith
  have hl := lim_lower (fun n => benefit_int hx (hv n)) (benefit_int hx hs)
    (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _) h2 hc
  filter_upwards [hl] with n hn
  rw [benefit_amount hx (hv n)] at hn
  change error μ (V n) < b
  linarith

end Spike

end Wits.Gaussian.V11
