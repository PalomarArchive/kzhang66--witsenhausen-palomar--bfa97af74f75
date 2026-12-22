/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Statistics

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def scores (p : Parameters) (D : Statistic) : Set ℝ :=
  {v | ∃ T h, Admissible p.source T h ∧ p.cost T h = p.optimum ∧ v = D T}
variable {D : Statistic} {m r : ℝ}

theorem exists_score (p : Parameters) (D : Statistic) : (scores p D).Nonempty := by
  obtain ⟨s,_,ha,ho⟩ := p.optimum_attained
  exact ⟨_,p.T s,p.d s,ha,ho,rfl⟩

theorem stable_limit (hs : stable p D) {V d : ℕ → ℝ → ℝ}
    (ha : ∀ n, Admissible p.source (V n) (d n))
    (hc : Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 p.optimum)) :
    ∃ v ∈ scores p D, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => D (V (k n))) atTop (𝓝 v) := by
  obtain ⟨k,s,hk,ht,ho,_,hx,hf,_⟩ := p.lemma_2_1_actions ha hc
  exact ⟨_,⟨p.T s,p.d s,ht,ho,rfl⟩,k,hk,hs (fun n => ha (k n)) ht ho hx
    (first_follows (fun n => ha (k n)) ht hf)⟩

theorem scores_compact (hs : stable p D) : IsCompact (scores p D) := by
  apply IsSeqCompact.isCompact
  intro w hw
  change ∀ n, ∃ T h, Admissible p.source T h ∧ p.cost T h = p.optimum ∧ w n = D T at hw
  choose V d ha ho he using hw
  have hc : Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 p.optimum) := by
    simp only [ho]
    exact tendsto_const_nhds
  obtain ⟨v,hv,k,hk,hl⟩ := stable_limit hs ha hc
  refine ⟨v,hv,k,hk,?_⟩
  exact hl.congr' (.of_forall fun n => (he (k n)).symm)

theorem score_margin (hs : stable p D) (hm : IsLeast (scores p D) m) (hr : r < m) :
    ∃ δ > 0, ∀ T h, Admissible p.source T h → p.cost T h < p.optimum+δ → r < D T := by
  by_contra! hn
  choose V d ha hv he using fun n => hn (η n) (eta_pos n)
  have hu : Tendsto (fun n => p.optimum+η n) atTop (𝓝 p.optimum) :=
    by simpa only [add_zero] using tendsto_const_nhds (x := p.optimum) |>.add eta_lim
  have hc : Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 p.optimum) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => cost_lower p.Kpos (ha n)) (fun n => (hv n).le)
  obtain ⟨v,hv,k,_,hl⟩ := stable_limit hs ha hc
  have hu' : v ≤ r := le_of_tendsto hl (.of_forall fun n => he (k n))
  exact (not_le.mpr hr) ((hm.2 hv).trans hu')

end Wits.Gaussian.V11
