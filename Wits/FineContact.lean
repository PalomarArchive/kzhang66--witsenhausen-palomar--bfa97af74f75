/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCounts

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {U H : ℕ → ℝ → ℝ} {L : ℕ → ℕ} {V : ℝ → ℝ}
variable {I : Set ℝ} {c M q : ℝ}

theorem contact {w : ℝ} (hm : 0 < M)
    (h : ∀ c : ℝ, 0 < c →
      3*c^2*w + 3*M^2*(M-w) ≤ M^3 + 2*c^3*q + 2*M^3*(1-q)) :
    q = w/M := by
  let g := fun c : ℝ => 2*c^3*q - 3*c^2*w
  have hl : IsLocalMin g M := by
    filter_upwards [lt_mem_nhds hm] with c hc
    change g M ≤ g c
    unfold g
    linarith only [h c hc]
  have hd : HasDerivAt g (6*M^2*q - 6*M*w) M := by
    unfold g
    convert ((((hasDerivAt_id' M).pow 3).const_mul 2).mul_const q).sub
      ((((hasDerivAt_id' M).pow 2).const_mul 3).mul_const w) using 1
    ring
  rw [eq_div_iff hm.ne']
  apply mul_left_cancel₀ hm.ne'
  linarith only [hl.hasDerivAt_eq_zero hd]

theorem cluster_unique {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ q : ℝ, Tendsto (u ∘ k) atTop (𝓝 q) → q = z) :
    Tendsto u atTop (𝓝 z) := by
  apply tendsto_def.mpr
  intro s hs
  by_contra hn
  have hf : ∃ᶠ n in atTop, u n ∉ s := not_eventually.mp hn
  have h1 (n : ℕ) := (hf.and_eventually (eventually_ge_atTop n)).exists
  choose k hk hk' using h1
  have hl : Tendsto k atTop atTop := tendsto_atTop_mono hk' tendsto_id
  obtain ⟨q,_,m,hm,hq⟩ := isCompact_Icc.tendsto_subseq (x := u ∘ k) (fun i => hu (k i))
  have he := h (k ∘ m) (hl.comp hm.tendsto_atTop) q hq
  subst q
  obtain ⟨n,hn⟩ := (hq.eventually hs).exists
  exact hk _ hn

end Wits.Gaussian.Fine
