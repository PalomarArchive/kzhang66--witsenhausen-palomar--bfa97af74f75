/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointSeries

@[expose] public section
/- Continuity of the true infinite objective on Cantor space,
   independent of any finite evaluation procedure. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
local instance : FirstCountableTopology Wits.Search.Profile :=
  TopologicalSpace.firstCountableTopology_induced _ (ℕ → ℝ) Subtype.val
namespace Wits.Search
set_option maxHeartbeats 850000

theorem strand_cont (b : Bool) (j : ℕ) :
    Continuous (fun r => value (strand r b j)) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop j).and (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventual_trunc (s := r) (f := id) tendsto_id (2*n^2)] with t h
  have he : rank t (2*n^2) = rank r (2*n^2) := by
    rw [← rank_trunc t,← rank_trunc r,show trunc (2*n^2) t = _ from h]
  rw [Real.dist_eq]
  exact (square_error he hn b).trans_lt hl

theorem profile_cont : Continuous profile :=
  (continuous_pi (fun j => strand_cont false j)).subtype_mk _

namespace Family
variable (f : Family)

def leastRow (a : Profile) (x : ℝ) := row f.K (f.R a) x (f.signal a x)
theorem leastRow_cont (hc : Continuous (fun q : Profile × ℝ => f.R q.1 q.2)) (x : ℝ) :
    Continuous (fun a => f.leastRow a x) := by
  let L := 2*|x|+f.D
  let g := fun a v => row f.K (f.R a) x v
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun q : Profile × ℝ => f.K*(q.2-x)^2+f.R q.1 q.2)
    exact (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2)).add hc
  have he (a : Profile) : sInf (g a '' Icc (-L) L) = f.leastRow a x := by
    apply IsLeast.csInf_eq
    refine ⟨⟨f.signal a x,abs_le.mp (growth f.hk (f.nn _ _) f.hd.le (f.at_signal a x)),rfl⟩,?_⟩
    rintro _ ⟨v,_,rfl⟩
    exact (f.signal_last a x).1 v
  simpa only [he] using (isCompact_Icc (a := -L) (b := L)).continuous_sInf (f := g) hg

theorem integrated_cont (hc : Continuous (fun q : Profile × ℝ => f.R q.1 q.2)) :
    Continuous f.tests.base := by
  letI := f.prob
  have hi : Integrable (fun x => f.K*(x^2+f.D^2)) f.μ :=
    (f.moment.add (integrable_const _)).const_mul _
  apply continuous_of_dominated (F := f.leastRow)
    (fun a => (f.signal_feasible a).2.aestronglyMeasurable) _ hi
    (.of_forall (f.leastRow_cont hc))
  intro a
  refine .of_forall fun x => ?_
  have hn : 0 ≤ f.leastRow a x :=
    add_nonneg (mul_nonneg f.hk.le (sq_nonneg _)) (f.nn _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact f.at_signal _ _

theorem charge_cont (hc : Continuous (fun q : Profile × ℝ => f.R q.1 q.2)) (j : ℕ) :
    Continuous (fun r => f.tests.charge r j) := by
  have hv : Continuous (fun r => f.tests.V r j) := continuous_const.mul (strand_cont true j)
  have hr : Continuous (fun r => f.R (profile r) (f.tests.V r j)) :=
    hc.comp (profile_cont.prodMk hv)
  have hmin := (f.leastRow_cont hc (f.points j)).comp profile_cont
  exact continuous_const.mul (continuous_const.min
    (((continuous_const.mul ((hv.sub continuous_const).pow 2)).add hr).sub hmin))

theorem total_cont (hc : Continuous (fun q : Profile × ℝ => f.R q.1 q.2)) :
    Continuous f.tests.total := by
  refine ((f.integrated_cont hc).comp profile_cont).add
    (continuous_tsum (f := fun j r => f.tests.charge r j) (f.charge_cont hc)
      (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)) ?_)
  intro j r
  rw [Real.norm_eq_abs,abs_of_nonneg (f.tests.charge_nonneg r j)]
  apply (mul_le_of_le_one_right (f.tests.weight_pos j).le (min_le_left _ _)).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
end Family
end Wits.Search

namespace Wits.Gaussian.Parameters
open Wits.Search
variable (p : Parameters)
theorem risk_joint : Continuous (fun q : Profile × ℝ => p.family.R q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hb : 0 ≤ 2*(p.σ+1) := by have := p.hs; positivity
  refine continuousAt_of_dominated (μ := noise)
    (F := fun q : Profile × ℝ => fun z => (q.2-trial p.σ q.1 (q.2+z))^2)
    (.of_forall fun q => (R_integrable (trial_cont _ _) hb (trial_bound p.hs q.1) q.2).aestronglyMeasurable)
    ?_ (major_integrable (3*(|w.2|+1)+2*(p.σ+1))) ?_
  · filter_upwards [(continuous_snd.continuousAt (x := w)).preimage_mem_nhds
      (Metric.ball_mem_nhds w.2 (by norm_num : (0:ℝ)<1))] with q hq
    have he : |q.2-w.2| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hq
    exact .of_forall fun z => risk_envelope hb (trial_bound p.hs q.1) _ _ z he
  · refine .of_forall fun z => ?_
    have hd : Continuous (fun q : Profile × ℝ => trial p.σ q.1 (q.2+z)) :=
      (trial_joint p.σ).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    exact ((continuous_snd.sub hd).pow 2).continuousAt

theorem objective_cont : Continuous p.F := p.family.total_cont p.risk_joint

theorem optimum_attained :
    ∃ r, p.F r = p.optimum ∧ Admissible p.source (p.T r) (p.d r) ∧
      p.cost (p.T r) (p.d r) = p.optimum := by
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMinOn univ_nonempty p.objective_cont.continuousOn
  have h := (p.best_iff r).mp fun s => hr (mem_univ s)
  obtain ⟨ha,hu,hl⟩ := p.decoded r
  exact ⟨r,h,ha,le_antisymm (hu.trans h.le) hl⟩
end Wits.Gaussian.Parameters
