/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveOptimize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem square_control (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) :
    p.mse S d T (p.fit T)^2 ≤ factor p*(delta p S d + gap p S T) := by
  obtain ⟨hc,hb,_⟩ := positive p
  obtain ⟨hn,hr,hd⟩ := D_range ha ht he
  have hm : 0 ≤ p.mse S d T (p.fit T) := integral_nonneg fun _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_trans (optimize hc hb hm hn hr (fun _ => total_price ha ht he))
  unfold factor
  rw [mul_assoc _ (cap (budget p))]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem fourth_control (ha : Admissible p.source S d)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    (he : delta p S d ≤ 1) :
    p.act S d T h ^ 4 ≤ factor p*(delta p S d + gap p S T) := by
  have hm : 0 ≤ p.mse S d T h := integral_nonneg fun _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn : 0 ≤ p.act S d T h := le_max_of_le_left (Real.sqrt_nonneg _)
  have h1 := pow_le_pow_left₀ hn (p.act_le ha ht) 4
  rw [show (4:ℕ) = 2*2 by decide,pow_mul (Real.sqrt _),Real.sq_sqrt hm] at h1
  apply h1.trans
  obtain ⟨r,hr,hs⟩ := p.exact_optimal_rep ht ho
  obtain ⟨hu,hf⟩ := p.in_canonical hr
  have h2 := square_control ha hu he
  rw [hf] at h2
  unfold gap at *
  rw [p.mse_same hs,Measure.map_congr hs.1]
  exact h2

theorem fourth_root (ha : Admissible p.source S d)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    (he : delta p S d ≤ 1) :
    p.act S d T h ≤ Real.sqrt (Real.sqrt (factor p)) *
      Real.sqrt (Real.sqrt (delta p S d+gap p S T)) := by
  have hf := fourth_control ha ht ho he
  have hg := (positive p).2.2
  have ha0 : 0 ≤ p.act S d T h := le_max_of_le_left (Real.sqrt_nonneg _)
  have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hf)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq ha0,Real.sqrt_mul hg.le,Real.sqrt_mul (Real.sqrt_nonneg _)] at h1
  exact h1

end Wits.Gaussian.Observe
