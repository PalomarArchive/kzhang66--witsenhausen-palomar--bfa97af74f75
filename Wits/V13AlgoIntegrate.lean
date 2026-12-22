/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoExpected
public import Wits.V13AlgoGate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

variable {j : ↥C → Bool}

theorem fitted_cont (h : Matches a p) (q : ℕ) : Continuous (p.fit ((output h).U q)) := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) ((output h).along.adm q).sig.aemeasurable).mpr inferInstance
  exact continuous_iff_continuousAt.mpr fun _ => (Inline.receiver_analytic _ _).continuousAt

theorem gated_integrable (h : Matches a p) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool) (d : Formula) :
    Integrable (gated p ((output h).U q) C j d) (p.source.prod noise) := by
  refine (bound_integrable a p d).1.mono' ?_ ?_
  · have ha : Continuous (fun t : ℝ × ℝ => actualPair p ((output h).U q) d t.1 t.2) := by
      have hg := fitted_cont h q
      unfold actualPair line
      fun_prop
    have he : gated p ((output h).U q) C j d =
        (Prod.fst ⁻¹' region C j).indicator (fun t : ℝ × ℝ => actualPair p ((output h).U q) d t.1 t.2) := by
      funext t
      by_cases hi : t.1 ∈ region C j <;> simp [gated,hi]
    rw [he]
    exact ha.aestronglyMeasurable.indicator (measurable_fst (connected C j).measurableSet)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (gated_nn _ _ _ _ _ _)]
  exact gated_upper h q C j d t

theorem gated_integral (h : Matches a p) (q : ℕ) (C : Finset ℚ) (j : ↥C → Bool) (d : Formula) :
    (∫ t, gated p ((output h).U q) C j d t ∂p.source.prod noise) =
      expense p ((output h).U q) (region C j) d := by
  rw [integral_prod _ (gated_integrable h q C j d),expense,
      ←integral_indicator (connected C j).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ region C j
  · have hs : (0:ℝ) ≤ stageLimit a := by exact_mod_cast (stageLimit_pos a).le
    have hi := R_integrable (fitted_cont h q) hs (fit_size h q) (line d x)
    simp only [gated,indicator_of_mem hx,actualPair,noise]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    rfl
  simp [gated,hx]

end Wits.Gaussian.V13.Knots.Algo
