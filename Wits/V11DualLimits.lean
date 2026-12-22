/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Quotient

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D : Statistic} {m M : ℝ}

theorem neg_stat (hd : controlled p D c) (hs : stable p D)
    (hm : IsGreatest (scores p D) M) :
    controlled p (-D) c ∧ stable p (-D) ∧ IsLeast (scores p (-D)) (-M) := by
  refine ⟨⟨hd.1,fun T hT => ?_⟩,?_,?_,?_⟩
  · simpa only [Pi.neg_apply,abs_neg] using hd.2 T hT
  · intro V d T h hv ht ho hx hq
    exact (hs hv ht ho hx hq).neg
  · obtain ⟨T,h,ht,ho,rfl⟩ := hm.1
    exact ⟨T,h,ht,ho,rfl⟩
  · rintro _ ⟨T,h,ht,ho,rfl⟩
    exact neg_le_neg (hm.2 ⟨T,h,ht,ho,rfl⟩)

theorem neg_tilt (p : Parameters) (D : Statistic) (t : ℝ) :
    tilted p (-D) t = tilted p D (-t) := by
  unfold tilted values
  simp only [Pi.neg_apply,mul_neg,neg_mul]

theorem reward_quotient (hd : controlled p D c) (hs : stable p D)
    (hm : IsGreatest (scores p D) M) :
    Tendsto (fun t => (p.optimum-tilted p D (-t))/t) (𝓝[>] 0) (𝓝 M) := by
  obtain ⟨hc,he,hl⟩ := neg_stat hd hs hm
  simpa only [neg_tilt,neg_neg,← neg_div,neg_sub] using (right_quotient hc he hl).neg

theorem left_quotient (hd : controlled p D c) (hs : stable p D)
    (hm : IsGreatest (scores p D) M) :
    Tendsto (fun t => (tilted p D t-p.optimum)/t) (𝓝[<] 0) (𝓝 M) := by
  have hn : Tendsto Neg.neg (𝓝[<] (0:ℝ)) (𝓝[>] 0) := by
    simpa using (tendsto_neg_nhdsLT (a := (0:ℝ)))
  simpa only [Function.comp_def,neg_neg,div_neg,← neg_div,neg_sub] using
    (reward_quotient hd hs hm).comp hn

theorem extrema_limits (hd : controlled p D c) (hs : stable p D) {δ : ℝ → ℝ}
    (hδ : Tendsto (fun t => δ t/t) (𝓝[>] 0) (𝓝 0)) :
    ∃ m M, IsLeast (scores p D) m ∧ IsGreatest (scores p D) M ∧
      Tendsto (fun t => (tilted p D t-p.optimum-δ t)/t) (𝓝[>] 0) (𝓝 m) ∧
      Tendsto (fun t => (p.optimum+δ t-tilted p D (-t))/t) (𝓝[>] 0) (𝓝 M) := by
  obtain ⟨m,hm⟩ := (scores_compact hs).exists_isLeast (exists_score p D)
  obtain ⟨M,hM⟩ := (scores_compact hs).exists_isGreatest (exists_score p D)
  refine ⟨m,M,hm,hM,?_,?_⟩
  · simpa only [sub_zero,sub_div] using (right_quotient hd hs hm).sub hδ
  · have h1 := (reward_quotient hd hs hM).add hδ
    rw [add_zero] at h1
    apply h1.congr'
    filter_upwards with t
    simp only [sub_div,add_div]
    ring

theorem differentiable_iff (hd : controlled p D c) (hs : stable p D) :
    DifferentiableAt ℝ (tilted p D) 0 ↔ (scores p D).Subsingleton := by
  obtain ⟨m,hm⟩ := (scores_compact hs).exists_isLeast (exists_score p D)
  obtain ⟨M,hM⟩ := (scores_compact hs).exists_isGreatest (exists_score p D)
  have h1 := right_quotient hd hs hm
  have h2 := left_quotient hd hs hM
  have hh (u : ℝ) : HasDerivAt (tilted p D) u 0 ↔
      Tendsto (fun t => (tilted p D t-p.optimum)/t) (𝓝[≠] 0) (𝓝 u) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [value_at_zero,zero_add,smul_eq_mul,div_eq_inv_mul]
  constructor
  · intro he
    have h3 := (hh _).mp he.hasDerivAt
    have h4 := tendsto_nhds_unique h1 (h3.mono_left (nhdsGT_le_nhdsNE _))
    have h5 := tendsto_nhds_unique h2 (h3.mono_left (nhdsLT_le_nhdsNE _))
    intro x hx y hy
    linarith [hm.2 hx,hM.2 hx,hm.2 hy,hM.2 hy]
  · intro he
    have h3 := he hM.1 hm.1
    rw [h3] at h2
    apply ((hh m).mpr ?_).differentiableAt
    rw [← nhdsLT_sup_nhdsGT]
    exact h2.sup h1

end Wits.Gaussian.V11
