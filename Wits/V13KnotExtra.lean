/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotConvergence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

open Sharp
variable {n : ℕ}
theorem exact_quantiles (p : Parameters) (hn : 0 < n)
    (h : ∀ i : ℕ, 0 < i → i < n →
      (∀ x ∈ s, x ≤ quant p ((i:ℝ)/n)) ∨ (∀ x ∈ s, quant p ((i:ℝ)/n) ≤ x)) :
    p.source.real s ≤ 1/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  by_contra! hb
  have hl (j : ℕ) (hj : j < n) : ∀ x ∈ s, (j:ℝ)/n ≤ rankP p x := by
    induction j with
    | zero => simpa using fun x (_ : x ∈ s) => (rank_mem p x).1.le
    | succ j ih =>
      have ht : ((j+1:ℕ):ℝ)/n ∈ unitI := by
        refine ⟨by positivity,(div_lt_iff₀ hp).mpr ?_⟩
        rw [one_mul]
        exact_mod_cast hj
      have he := rank_quant p ht
      rcases h (j+1) (by omega) hj with h1|h1
      · have h2 := rank_band (s := s) p
          (show (j:ℝ)/n ≤ ((j+1:ℕ):ℝ)/n by push_cast;gcongr;linarith)
          (fun x hx => ⟨ih (by omega) x hx,((rank_strict p).monotone (h1 x hx)).trans_eq he⟩)
        push_cast at h2
        rw [add_div] at h2
        linarith
      exact fun x hx => he.symm.trans_le ((rank_strict p).monotone (h1 x hx))
  have ht := rank_band (s := s) p
    (show ((n-1:ℕ):ℝ)/n ≤ 1 by
      rw [div_le_iff₀ hp,one_mul]
      exact_mod_cast Nat.sub_le n 1)
    (fun x hx => ⟨hl (n-1) (by omega) x hx,(rank_mem p x).2.le⟩)
  rw [Nat.cast_sub hn,Nat.cast_one,sub_div,div_self hp.ne'] at ht
  linarith

theorem without_search {ι : Type} [Fintype ι] (G : Partition p ι) (ha : Signal p A)
    (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M) (hd : ∀ i, (aux p).source.real (G.cell i) ≤ ρ) :
    max (fittedCost p A - table G A) 0 ≤ fittedCost p A - Knots.L p A ∧
    fittedCost p A - Knots.L p A ≤ fittedCost p A - table G A + budget p M * ρ^2 := by
  obtain ⟨hl,hu⟩ := bound_B1 G ha hm hd
  have hh : Knots.L p A ≤ fittedCost p A := by
    obtain ⟨B,hb,hc,h⟩ := best_response ha
    rw [lower_eq (show Response p A B from ⟨ha,signal_sq hc,hb⟩)]
    exact h
  exact ⟨max_le (by linarith) (by linarith),by linarith⟩

theorem constant_grid (h : Response p A B) (hm : mean p s m)
    (hp : 0 < p.source.real s) (hr : 0 < r) :
    ∀ᶠ j in atTop, (∫ x in s, bill p A x (Wits.Grid.down j (B m)) ∂p.source)
      < Hcell p A s m + p.source.real s*r/4 := by
  have hc : Continuous (bill p A m) := by
    have hi := h.smooth
    unfold bill row
    fun_prop
  have he := (hc.tendsto (B m)).comp (Wits.Grid.down_limit tendsto_id (tendsto_const_nhds (x := B m)))
  have hu := (he.const_mul (p.source.real s)).add_const (p.k^2*(∫ x in s, (x-m)^2 ∂p.source))
  rw [(best_constant h hm).1,const_formula p A hm]
  filter_upwards [hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < p.source.real s*r/4 by positivity)))] with j hj
  rw [const_formula p A hm]
  exact hj
end Knots

end Wits.Gaussian.V13
