/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11UniformGap
public import Wits.V11Energy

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
structure Rare (μ : Measure ℝ) (S : ℝ → ℝ) (E : ℕ → Set ℝ) (L : ℝ) : Prop where
  meas : ∀ n, MeasurableSet (E n)
  pos : ∀ n, 0 < μ.real (E n)
  small : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0)
  gone : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n
  bound : ∀ n, ∀ x ∈ E n, |S x| ≤ L
  lower : 0 ≤ L

theorem rare_sets (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (hs : Measurable S) :
    ∃ E L, Rare μ S E L := by
  let B := fun (N : ℕ) (a b : ℚ) => {x | |S x| ≤ N} ∩ Ioo (a:ℝ) (b:ℝ)
  have hk : ∀ᵐ x ∂μ, ∀ (N : ℕ) (a b : ℚ), x ∈ B N a b → μ (B N a b) ≠ 0 := by
    simp only [ae_all_iff]
    intro N a b
    by_cases he : μ (B N a b) = 0
    · have h : ∀ᵐ x ∂μ, x ∉ B N a b := by rw [ae_iff];simpa using he
      exact h.mono (fun _ hn hx => False.elim (hn hx))
    exact .of_forall (fun _ _ => he)
  obtain ⟨z,hz⟩ := hk.exists
  obtain ⟨N,hN⟩ := exists_nat_gt |S z|
  obtain ⟨r,_,hr,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let E := fun n => {x | |S x| ≤ N} ∩ Ioo (z-r n) (z+r n)
  have hm (n) : MeasurableSet (E n) :=
    (measurableSet_le (continuous_abs.measurable.comp hs) measurable_const).inter measurableSet_Ioo
  have hp (n) : 0 < μ.real (E n) := by
    obtain ⟨a,ha,h1⟩ := exists_rat_btwn (sub_lt_self z (hr n))
    obtain ⟨b,h2,hb⟩ := exists_rat_btwn (lt_add_of_pos_right z (hr n))
    have h3 := hz N a b ⟨hN.le,h1,h2⟩
    have h4 : B N a b ⊆ E n := fun _ h => ⟨h.1,ha.trans h.2.1,h.2.2.trans hb⟩
    exact ENNReal.toReal_pos (ne_of_gt ((pos_iff_ne_zero.mpr h3).trans_le
      (measure_mono h4))) (measure_ne_top _ _)
  have hg : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
    have h0 : ∀ᵐ x ∂μ, x ≠ z := by rw [ae_iff];simp
    filter_upwards [h0] with x hx
    rcases lt_or_gt_of_ne hx with hu|hu
    · filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr hu))] with n hn
      exact fun h => (not_lt.mpr (by linarith : x ≤ z-r n)) h.2.1
    filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr hu))] with n hn
    exact fun h => (not_lt.mpr (by linarith : z+r n ≤ x)) h.2.2
  refine ⟨E,N,hm,hp,?_,hg,fun _ _ h => h.1,by positivity⟩
  have hd : Tendsto (fun n => ∫ x, (E n).indicator (1 : ℝ → ℝ) x ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (measurable_const.indicator (hm n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      simp only [indicator]
      split <;> norm_num
    filter_upwards [hg] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ hn => (indicator_of_notMem hn _).symm)
  simp only [integral_indicator_one (hm _),integral_zero] at hd
  exact hd

end Spike

end Wits.Gaussian.V11
