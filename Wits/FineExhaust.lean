/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineIntegrate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}

def core (T : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  Icc (-(n:ℝ)) (n:ℝ) ∩ ⋂ y ∈ (clear T)ᶜ, {x | 1/((n:ℝ)+1) ≤ dist x y}
theorem core_compact (T : ℝ → ℝ) (n : ℕ) : IsCompact (core T n) :=
  isCompact_Icc.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const))
theorem core_clear (T : ℝ → ℝ) (n : ℕ) : core T n ⊆ clear T := by
  intro x hx
  by_contra hn
  have he : 1/((n:ℝ)+1) ≤ dist x x := mem_iInter₂.mp hx.2 x hn
  rw [dist_self] at he
  exact (not_le.mpr (by positivity : 0 < 1/((n:ℝ)+1))) he
theorem core_inc (T : ℝ → ℝ) : Monotone (core T) := by
  intro i j hij x hx
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  refine ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,mem_iInter₂.mpr ?_⟩
  intro y hy
  exact (one_div_le_one_div_of_le (by positivity) (add_le_add_left h 1)).trans
      (show 1/((i:ℝ)+1) ≤ dist x y from mem_iInter₂.mp hx.2 y hy)
theorem core_union (T : ℝ → ℝ) : ⋃ n, core T n = clear T := by
  refine Subset.antisymm (iUnion_subset (core_clear T)) ?_
  intro x hx
  obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp (clear_open T) x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (max |x| (1/ε))
  refine mem_iUnion.mpr ⟨n,abs_le.mp (max_lt_iff.mp hn).1.le,mem_iInter₂.mpr ?_⟩
  intro y hy
  have hh : ε ≤ dist x y := le_of_not_gt fun h => hy (hε (Metric.mem_ball.mpr (by rwa [dist_comm])))
  apply le_trans _ hh
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ he).mp (max_lt_iff.mp hn).2]

theorem mass_integrable_of (ht : T ∈ p.canonical) {C : ℝ}
    (hh : ∀ n, (∫ x in core T n, mass p T x) ≤ C) : Integrable (mass p T) := by
  have ha : (⋃ n, core T n) =ᵐ[volume] (univ : Set ℝ) := by
    rw [core_union]
    filter_upwards [clear_ae ht] with x hx
    exact ⟨fun _ => mem_univ x,fun _ => hx⟩
  refine ⟨(mass_meas p T).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (mass_nn ht))).mpr ?_⟩
  rw [← setLIntegral_univ,← Measure.restrict_congr_set ha,
    setLIntegral_iUnion_of_directed _ (core_inc T).directed_le]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  apply iSup_le
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal
    (mass_int_on p (core_compact T n) (core_clear T n)) (.of_forall (mass_nn ht))]
  exact ENNReal.ofReal_le_ofReal (hh n)

theorem mass_exhaust (ht : T ∈ p.canonical) (hi : Integrable (mass p T)) :
    Tendsto (fun n => ∫ x in core T n, mass p T x) atTop (𝓝 (∫ x, mass p T x)) := by
  simp_rw [← integral_indicator (core_compact T _).measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (mass p T)
    (.of_forall fun n => (hi.indicator (core_compact T n).measurableSet).aestronglyMeasurable) _ hi
  · filter_upwards [clear_ae ht] with x hx
    rw [← core_union] at hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono
      (fun m hm => (indicator_of_mem (core_inc T hm hn) _).symm))
  exact .of_forall fun n => .of_forall fun x => (norm_indicator_le_norm_self _ _).trans
    (by rw [Real.norm_eq_abs,abs_of_nonneg (mass_nn ht x)])

end Wits.Gaussian.Fine
