/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Optimality

@[expose] public section
/- Cost and description clauses of Theorem 4.1 for the physical channel.
   The finite evaluation hypothesis is visible in Data.err, and hm is
   the table-cost part of (4.6). The index q denotes stage q+1. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Wits.Search
variable (p : Parameters)

theorem selected_solution (e : Data) (hf : e.F = p.F) :
    ∃ r, Tendsto e.seq atTop (𝓝 r) ∧ (∀ t, p.F t = p.optimum → Before r t) ∧
      p.F r = p.optimum ∧ Admissible p.source (p.T r) (p.d r) ∧
      p.cost (p.T r) (p.d r) = p.optimum ∧
      (∀ S h, Admissible p.source S h → p.cost (p.T r) (p.d r) ≤ p.cost S h) ∧
      (∀ j, p.family.tests.V r j = p.T r (p.x j)) ∧
      (∀ x, Tendsto (p.T r) (𝓝[>] x) (𝓝 (p.T r x))) := by
  obtain ⟨r,ht,hb,hl⟩ := e.limit_least
  have hg (s : Bits) : e.best s ↔ p.F s = p.optimum := by
    unfold Data.best
    rw [hf]
    exact p.best_iff s
  have ho := (hg r).mp hb
  obtain ⟨s,hs,_,_,hv⟩ := p.family.tests.search_largest e hf
  have he := tendsto_nhds_unique ht hs
  subst s
  obtain ⟨ha,hu,hd⟩ := p.decoded r
  have hj := le_antisymm (hu.trans ho.le) hd
  refine ⟨r,ht,fun t h => hl t ((hg t).mpr h),ho,ha,hj,
    fun _ _ h => hj.le.trans (cost_lower p.Kpos h),hv,?_⟩
  exact right_continuous p.Kpos (p.family.cont (profile r)) (p.signal_last r)

theorem score_bounds (e : Data) (hf : e.F = p.F) (q : ℕ) :
    e.z q - η q/2 ≤ p.optimum ∧ p.optimum ≤ e.z q + η q/2 := by
  obtain ⟨r,_,hb,_⟩ := e.limit_least
  have he : e.F r = p.optimum := by
    unfold Data.best at hb
    rw [hf] at hb ⊢
    exact (p.best_iff r).mp hb
  exact ⟨(e.lower q r).trans_eq he,he.ge.trans (e.upper q hb)⟩

theorem table_bounds (e : Data) (hf : e.F = p.F) (S h : ℕ → ℝ → ℝ)
    (ha : ∀ q, Admissible p.source (S q) (h q))
    (hm : ∀ q, p.cost (S q) (h q) ≤ e.scoreAt q (e.seq (q+1)) + η q/2) :
    (∀ q, let L := e.z q-η q/2
          let U := e.z q+7*η q/2
          L ≤ p.optimum ∧ p.optimum ≤ p.cost (S q) (h q) ∧
            p.cost (S q) (h q) ≤ U ∧ U-L ≤ (1/2:ℝ)^(q+1)) ∧
    Tendsto (fun q => p.cost (S q) (h q)) atTop (𝓝 p.optimum) := by
  have hq (q) := (e.enclosure q _ (e.rule q).1.2.1 _ (hm q)).2
  refine ⟨fun q => ⟨(p.score_bounds e hf q).1,cost_lower p.Kpos (ha q),hq q⟩,?_⟩
  have hup : Tendsto (fun q => p.optimum+4*η q) atTop (𝓝 p.optimum) := by
    simpa using (eta_lim.const_mul 4).const_add p.optimum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
  · exact fun q => cost_lower p.Kpos (ha q)
  · intro q
    change p.cost (S q) (h q) ≤ p.optimum+4*η q
    linarith [(hq q).1,(p.score_bounds e hf q).1]
end Wits.Gaussian.Parameters
