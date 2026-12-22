/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveGap
public import Wits.ObserveFisher

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem switch_bound (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) :
    p.cost S (p.fit T) - p.cost S (p.fit S) ≤ cap (budget p) * gap p S T := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have h0 : delta p T (p.fit T) ≤ 1 := by rw [delta,ht.2.1];linarith
  have hh := projection_formula p.source_moment.1 (admissible_obs ha ht.1) (p.k^2)
  change p.cost S (p.fit T) = p.cost S (p.fit S) + _ at hh
  rw [hh,add_sub_cancel_left]
  exact fisher_bound (prior_budget ha he) (prior_budget ht.1 h0)

theorem fixed_excess (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) : delta p S (p.fit T) ≤ D p S d T := by
  have hf : p.cost S (p.fit S) ≤ p.cost S d := refit p.source_moment.1 ha _
  unfold D delta
  linarith [switch_bound ha ht he]

theorem mse_fit (ha : Admissible p.source S d) :
    p.mse S d S (p.fit S) = p.cost S d - p.cost S (p.fit S) := by
  apply Eq.trans _ (shared_projection p.source_moment.1 ha (p.k^2))
  unfold Parameters.mse diffSq executed Parameters.fit
  simp

theorem mse_switch (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) : p.mse S d S (p.fit T) ≤ 2*D p S d T := by
  apply le_trans (p.mse_via ha (admissible_obs ha ht.1) (fitted_admissible p.source_moment.1 ha))
  change 2*(p.mse S d S (p.fit S)+p.mse S (p.fit T) S (p.fit S)) ≤ _
  rw [mse_fit ha,mse_fit (admissible_obs ha ht.1)]
  have he0 : p.optimum ≤ p.cost S (p.fit S) :=
    cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha)
  unfold D delta
  linarith [switch_bound ha ht he]

theorem mse_symmetric (p : Parameters) (S d T h : ℝ → ℝ) :
    p.mse S d T h = p.mse T h S d := by
  unfold Parameters.mse
  exact integral_congr_ae (.of_forall fun w => by ring)

theorem receiver_change (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) :
    p.mse S d T (p.fit T) ≤ 4*D p S d T + 2*p.mse S (p.fit T) T (p.fit T) := by
  have hi := p.mse_via ha ht.1 (admissible_obs ha ht.1)
  rw [mse_symmetric p T (p.fit T) S (p.fit T)] at hi
  linarith [mse_switch ha ht he]

end Wits.Gaussian.Observe
