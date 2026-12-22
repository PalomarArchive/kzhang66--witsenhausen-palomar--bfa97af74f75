/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridPolicy

@[expose] public section
/- Uniform physical cost and action accuracy over all extensions.
   The score and table errors are not hypotheses of these theorems. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Actions
set_option maxHeartbeats 1400000
variable (p : Parameters)

theorem growth_cost_limit {S h : ℕ → ℝ → ℝ} {T d : ℝ → ℝ}
    (ha : ∀ n, Admissible p.source (S n) (h n)) (ho : Admissible p.source T d)
    {B : ℝ} (hb : 0 ≤ B) (hs : ∀ n x, |S n x| ≤ 2*|x|+B)
    (hd : ∀ n y, |h n y| ≤ 2*|y|+B)
    (ht : ∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (T x)))
    (hc : Continuous d)
    (he : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |h n y - d y| < ε) :
    Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 (p.cost T d)) := by
  have hx : Integrable (fun w : ℝ × ℝ => w.1^2) (p.source.prod noise) := by
    have hv : Integrable (fun x : ℝ => x^2) ((p.source.prod noise).map Prod.fst) := by
      simpa using p.source_moment.1
    exact hv.comp_measurable measurable_fst
  let b := fun w => (2*p.k^2+2)*envelope B w + 2*p.k^2*w.1^2
  have hi : Integrable b (p.source.prod noise) :=
    ((p.envelope_integrable B).const_mul _).add (hx.const_mul _)
  have hz : ∀ᵐ w ∂p.source.prod noise, Tendsto (fun n => S n w.1) atTop (𝓝 (T w.1)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ht
  suffices Tendsto (fun n => ∫ w, p.energy (S n) (h n) w ∂p.source.prod noise)
      atTop (𝓝 (∫ w, p.energy T d w ∂p.source.prod noise)) by
    simp_rw [(p.energy_integral ho).2,fun n => (p.energy_integral (ha n)).2] at this
    exact this
  refine tendsto_integral_of_dominated_convergence b
    (fun n => (p.energy_integral (ha n)).1.aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (p.energy_nn _ _ _)]
    have hv := envelope_bound hb (hs n) (hd n) w
    have h₁ : (S n w.1-w.1)^2 ≤ 2*envelope B w+2*w.1^2 := by
      linarith [sq_nonneg (S n w.1+w.1),sq_nonneg (h n (S n w.1+w.2))]
    unfold energy squareErr b
    linarith [mul_le_mul_of_nonneg_left h₁ p.Kpos.le,sq_nonneg (S n w.1+h n (S n w.1+w.2))]
  filter_upwards [hz] with w hw
  have hv := receiver_at_moving_input hc (hw.add_const w.2) he
  exact ((((hw.sub_const w.1).pow 2).const_mul (p.k^2)).add ((hw.sub hv).pow 2))

def gridA (n : ℕ) (r : Bits) := p.firstTable n (cut n r)
def gridB (n : ℕ) (r : Bits) := p.otherTable n (cut n r)

theorem grid_moving (hp : p.rationalStates) {k : ℕ → ℕ} {s : ℕ → Bits} {r : Bits}
    (hk : Tendsto k atTop atTop) (ht : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun i => p.cost (p.gridA (k i) (s i)) (p.gridB (k i) (s i)))
      atTop (𝓝 (p.cost (p.T r) (p.d r))) ∧
    Tendsto (fun i => p.mse (p.gridA (k i) (s i)) (p.gridB (k i) (s i)) (p.T r) (p.d r))
      atTop (𝓝 0) := by
  let S := fun i => p.gridA (k i) (s i)
  let h := fun i => p.gridB (k i) (s i)
  have ha (i) : Admissible p.source (S i) (h i) := p.grid_admissible hp _ _
  have hs (i x) : |S i x| ≤ 2*|x|+p.tableBound := p.firstTable_bound _ _ _
  have hd (i y) : |h i y| ≤ 2*|y|+p.tableBound := p.otherTable_bound _ _ _
  have hg (x : ℝ) (hx : x ∉ range p.x) :
      Tendsto (fun i => p.gap (s i) x (S i x)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hk.eventually (p.grid_gap |x| he)] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi (s i) x le_rfl (fun j _ h' => hx ⟨j,h'.symm⟩)
  have hl : p.localApprox h s := by
    intro M ε he
    filter_upwards [hk.eventually (p.grid_other M he)] with i hi
    exact hi (s i)
  have ht' := p.signal_limit_ae ht hs hg p.source
  have hd' := p.receiver_limit ht hl
  exact ⟨p.growth_cost_limit ha (p.decoded r).1 p.tableBound_pos hs hd ht'
      (trial_cont _ _) hd',
    p.mse_limit p.tableBound_pos hs hd (fun i => (ha i).sig) (fun i => (ha i).recv) ht' hd'⟩

theorem grid_cost (hp : p.rationalStates) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, p.cost (p.gridA n r) (p.gridB n r) < p.F r + ε := by
  let f := fun n r => max (p.cost (p.gridA n r) (p.gridB n r)-p.F r) 0
  have hh : ∀ᶠ n in atTop, ∀ r ∈ (univ : Set Bits), f n r < ε := by
    refine uniform_lt isCompact_univ ?_ he
    intro k s r hk _ _ ht
    have h := (((p.grid_moving hp hk ht).1.sub ((p.objective_cont.tendsto r).comp ht)).max
      (tendsto_const_nhds (x := (0:ℝ))))
    rw [max_eq_right (sub_nonpos.mpr (p.decoded r).2.1)] at h
    exact h
  filter_upwards [hh] with n hn
  intro r
  have h := (max_lt_iff.mp (hn r (mem_univ _))).1
  linarith

theorem grid_mse (hp : p.rationalStates) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, p.mse (p.gridA n r) (p.gridB n r) (p.T r) (p.d r) < ε := by
  by_contra h
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hk'
  choose s hs using hk'
  obtain ⟨r,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := s) (fun _ => mem_univ _)
  have hl := (((p.grid_moving hp (hk.comp hφ).tendsto_atTop ht).2.add
    (p.decoded_mse ht)).const_mul 2)
  rw [zero_add,mul_zero] at hl
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact not_lt_of_ge ((hs (φ i)).trans (p.mse_via (p.grid_admissible hp _ _)
    (p.decoded _).1 (p.decoded r).1)) hi

theorem grid_score {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, |(down n (p.F (cut n r)):ℝ) - p.F r| < ε := by
  let f := fun n r => |(down n (p.F (cut n r)):ℝ) - p.F r|
  suffices ∀ᶠ n in atTop, ∀ r ∈ (univ : Set Bits), f n r < ε by simpa [f] using this
  refine uniform_lt isCompact_univ ?_ he
  intro k s r hk _ _ ht
  have h := ((down_limit hk ((p.objective_cont.tendsto r).comp (cut_limit hk ht))).sub
    ((p.objective_cont.tendsto r).comp ht)).abs
  rw [sub_self,abs_zero] at h
  exact h
end Wits.Gaussian.Parameters
