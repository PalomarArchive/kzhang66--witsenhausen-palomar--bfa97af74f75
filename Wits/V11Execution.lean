/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Energy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem cost_continuity {V d : ℕ → ℝ → ℝ} (ha : ∀ n, Admissible p.source (V n) (d n))
    (ht : Admissible p.source T h) (hb : ∀ n y, |d n y| ≤ 2*|y|+b)
    (hl : LocalLimit d h) (hh : Continuous h)
    (hv : Tendsto (fun n => firstSq p (V n) T) atTop (𝓝 0)) :
    Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 (p.cost T h)) := by
  apply all_subsequences
  intro k hk
  have hs (n) := first_int (signal_sq (ha (k n))) (signal_sq ht)
  obtain ⟨j,hj,hj'⟩ := loss_subseq hs (fun _ _ => sq_nonneg _) (hv.comp hk.tendsto_atTop)
  refine ⟨j,hj,energy_along (V := V ∘ k ∘ j) (d := d ∘ k ∘ j)
    (fun n => ha _) ht (fun n => hb _) (loc_subseq hl (hk.comp hj)) hh
    (hv.comp (hk.comp hj).tendsto_atTop) ?_⟩
  have h' : ∀ᵐ x ∂p.source, Tendsto (fun n => V (k (j n)) x) atTop (𝓝 (T x)) := by
    filter_upwards [hj'] with x hx
    apply exec_limit (a := fun _ => 0) (v := fun _ => T x) (fun _ => le_rfl) _ tendsto_const_nhds
    simpa only [zero_add] using hx
  exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h'

theorem execution_backward {V d : ℕ → ℝ → ℝ} {r : Bits}
    (ha : ∀ n, Admissible p.source (V n) (d n))
    (hb : ∀ n y, |d n y| ≤ 2*|y|+b) (hl : LocalLimit d (p.d r))
    (hv : Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 p.optimum)) :
    Tendsto (fun n => p.mse (V n) (d n) (p.T r) (p.d r)) atTop (𝓝 0) := by
  apply all_subsequences
  intro k hk
  obtain ⟨j,s,hj,hs,ho,hd,_,hloss,_⟩ := p.lemma_2_1_actions
    (S := V ∘ k) (h := d ∘ k) (fun n => ha _) (hv.comp hk.tendsto_atTop)
  have h1 (n) := ha (k (j n))
  have hu := first_follows h1 hs hloss
  have hr : Continuous (p.d r) := trial_cont _ _
  have ha' := cross_admissible (signal_sq hs) hr.measurable (trial_bound p.hs (profile r))
  have hc := cost_continuity h1 ha' (fun n => hb _) (loc_subseq hl (hk.comp hj)) hr hu
  have eq : p.cost (p.T s) (p.d r) = p.optimum :=
    tendsto_nhds_unique hc (hv.comp (hk.comp hj).tendsto_atTop)
  have hj' : p.d r = p.d s := by
    apply Measure.eq_of_ae_eq (μ := volume) _ hr (trial_cont _ _)
    have h0 := ((refit_eq p.source_moment.1 ha' (p.k^2)).mp
      (show p.cost (p.T s) (p.d r) = p.cost (p.T s) (post (p.source.map (p.T s))) by
        rw [← hd,eq,ho]))
    rwa [← hd] at h0
  have ht : p.T r = p.T s := by
    funext x
    have hr' := p.signal_last r x
    have hs' := p.signal_last s x
    rw [hj'] at hr'
    exact le_antisymm (hs'.2 _ hr'.1) (hr'.2 _ hs'.1)
  rw [ht,hj']
  exact ⟨j,hj,hloss⟩

theorem refitting_convergence {V d : ℕ → ℝ → ℝ}
    (ha : ∀ n, Admissible p.source (V n) (d n)) (ht : Admissible p.source T h)
    (hc : Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 p.optimum))
    (hm : Tendsto (fun n => p.mse (V n) (d n) T h) atTop (𝓝 0)) :
    Tendsto (fun n => p.mse (V n) (p.fit (V n)) T h) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => 2*(p.cost (V n) (d n)-p.optimum+p.mse (V n) (d n) T h))
      atTop (𝓝 0) := by simpa using ((hc.sub_const p.optimum).add hm).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  intro n
  have ha' : Admissible p.source (V n) (p.fit (V n)) := fitted_admissible p.source_moment.1 (ha n)
  apply (p.mse_via ha' ht (ha n)).trans
  have e1 : p.mse (V n) (p.fit (V n)) (V n) (d n) =
      p.cost (V n) (d n)-p.cost (V n) (p.fit (V n)) := by
    apply Eq.trans _ (shared_projection p.source_moment.1 (ha n) _)
    unfold mse diffSq executed fit
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  have e2 : p.mse T h (V n) (d n) = p.mse (V n) (d n) T h := by
    unfold mse
    exact integral_congr_ae (.of_forall fun _ => by ring)
  dsimp only
  rw [e1,e2]
  linarith [show p.optimum ≤ p.cost (V n) (p.fit (V n)) from cost_lower p.Kpos ha']

end Wits.Gaussian.V11
