module

public import Bridge.Definitions
public import Wits.Compactness
public import Wits.ActionMetric
public import Wits.CanonicalPoints

@[expose] public section

/-! The model of `Challenge.lean` agrees with the model of the library. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian

variable (p : Parameters)

theorem admissible_iff {s h : ℝ → ℝ} :
    Witsenhausen.Admissible p.σ s h ↔ Wits.Gaussian.Admissible p.source s h :=
  ⟨fun a => ⟨a.1, a.2, a.3, a.4⟩, fun a => ⟨a.1, a.2, a.3, a.4⟩⟩

theorem cost_eq (s h : ℝ → ℝ) : Witsenhausen.cost p.k p.σ s h = p.cost s h := rfl

theorem optimal_eq : optimalCost p.k p.σ = p.optimum := by
  unfold optimalCost Parameters.optimum Jstar
  congr 1
  ext c
  simp only [mem_setOf_eq, admissible_iff p]
  rfl

theorem density_eq (s : ℝ → ℝ) : observationDensity p.σ s = p.obs s := rfl

theorem fit_eq (s : ℝ → ℝ) : fittedReceiver p.σ s = p.fit s := rfl

theorem risk_eq (h : ℝ → ℝ) : risk h = R h := rfl

theorem row_eq (h : ℝ → ℝ) (x : ℝ) : rowCost p.k h x = Wits.row (p.k ^ 2) (R h) x := rfl

theorem minimum_eq (h : ℝ → ℝ) : minCost p.k h = p.minimum h := rfl

theorem excess_eq (h : ℝ → ℝ) (x v : ℝ) :
    Witsenhausen.excess p.k h x v = p.excess h x v := rfl

theorem dist_eq (s d t h : ℝ → ℝ) : actionDist p.σ s d t h = p.act s d t h := rfl

theorem signals_eq : optimalSignals p.k p.σ = p.canonical := by
  ext t
  change Witsenhausen.Admissible p.σ t (p.fit t) ∧ p.cost t (p.fit t) = optimalCost p.k p.σ ∧ _ ↔ _
  rw [admissible_iff p, optimal_eq p]
  rfl

/-- Convergence on bounded intervals is locally uniform convergence. -/
theorem locally_uniform {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (h : Loc F G) :
    TendstoLocallyUniformly F G atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  filter_upwards [h (|x| + 1) ε hε] with n hn y hy
  rw [dist_comm, Real.dist_eq]
  apply hn
  have hd : |y - x| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hy
  linarith [abs_sub_abs_le_abs_sub y x]

theorem locally_uniform_two {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} (h : Parameters.Loc2 F G) :
    TendstoLocallyUniformly (fun n (z : ℝ × ℝ) => F n z.1 z.2) (fun z => G z.1 z.2) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
  filter_upwards [h (max |z.1| |z.2| + 1) ε hε] with n hn y hy
  rw [dist_comm, Real.dist_eq]
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
  apply hn
  · linarith [abs_sub_abs_le_abs_sub y.1 z.1, le_max_left |z.1| |z.2|]
  · linarith [abs_sub_abs_le_abs_sub y.2 z.2, le_max_right |z.1| |z.2|]

theorem smooth_two {f : ℝ → ℝ} (h : Parameters.smoothTwice f) : ContDiff ℝ 2 f := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨h₁, by simp, ?_⟩
  exact contDiff_one_iff_deriv.mpr ⟨h₂, h₃⟩

/-- Mean square convergence of both actions. -/
theorem dist_tendsto {s d : ℕ → ℝ → ℝ} {t h : ℝ → ℝ}
    (hs : ∀ n, Wits.Gaussian.Admissible p.source (s n) (d n))
    (ht : Wits.Gaussian.Admissible p.source t h)
    (hm : Tendsto (fun n => p.mse (s n) (d n) t h) atTop (𝓝 0)) :
    Tendsto (fun n => actionDist p.σ (s n) (d n) t h) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => √(p.mse (s n) (d n) t h)) atTop (𝓝 0) := by
    simpa using hm.sqrt
  exact squeeze_zero (fun n => le_max_of_le_left (Real.sqrt_nonneg _))
    (fun n => p.act_le (hs n) ht) h0

/-- Conversely, the actions determine the mean square error. -/
theorem mse_le {s d t h : ℝ → ℝ} (hs : Wits.Gaussian.Admissible p.source s d)
    (ht : Wits.Gaussian.Admissible p.source t h) :
    p.mse s d t h ≤ 2 * actionDist p.σ s d t h ^ 2 := by
  have hi := p.loss2_int hs ht
  have m1 := hs.sig
  have m2 := ht.sig
  have m3 := hs.recv
  have m4 := ht.recv
  have hf : Integrable (fun w : ℝ × ℝ => (s w.1 - t w.1) ^ 2) (p.source.prod Wits.Gaussian.noise) := by
    refine hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hg : Integrable (fun w : ℝ × ℝ => (d (s w.1 + w.2) - h (t w.1 + w.2)) ^ 2)
      (p.source.prod Wits.Gaussian.noise) := by
    refine hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have e : p.mse s d t h = (∫ x, (s x - t x) ^ 2 ∂p.source) +
      ∫ w, (d (s w.1 + w.2) - h (t w.1 + w.2)) ^ 2 ∂p.source.prod Wits.Gaussian.noise := by
    unfold Parameters.mse
    rw [integral_add hf hg, integral_prod _ hf]
    simp
  have h1 : (∫ x, (s x - t x) ^ 2 ∂p.source) ≤ actionDist p.σ s d t h ^ 2 := by
    rw [← Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (s x - t x))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have h2 : (∫ w, (d (s w.1 + w.2) - h (t w.1 + w.2)) ^ 2 ∂p.source.prod Wits.Gaussian.noise) ≤
      actionDist p.σ s d t h ^ 2 := by
    rw [← Real.sq_sqrt (integral_nonneg fun w : ℝ × ℝ =>
      sq_nonneg (d (s w.1 + w.2) - h (t w.1 + w.2)))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  rw [e]
  linarith

theorem dist_tendsto_iff {s d : ℕ → ℝ → ℝ} {t h : ℝ → ℝ}
    (hs : ∀ n, Wits.Gaussian.Admissible p.source (s n) (d n))
    (ht : Wits.Gaussian.Admissible p.source t h) :
    Tendsto (fun n => actionDist p.σ (s n) (d n) t h) atTop (𝓝 0) ↔
      Tendsto (fun n => p.mse (s n) (d n) t h) atTop (𝓝 0) := by
  refine ⟨fun ha => ?_, dist_tendsto p hs ht⟩
  have h0 : Tendsto (fun n => 2 * actionDist p.σ (s n) (d n) t h ^ 2) atTop (𝓝 0) := by
    simpa using (ha.pow 2).const_mul 2
  refine squeeze_zero (fun n => integral_nonneg fun w => ?_) (fun n => mse_le p (hs n) ht) h0
  positivity

end Witsenhausen.Bridge

end
