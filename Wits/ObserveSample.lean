/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveWeighted

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def rawC (p : Parameters) := 1+4*fine p+4*amp (budget p)+2*residual p
def costC (p : Parameters) := factor p * rawC p
theorem raw_pos (p : Parameters) : 0 < rawC p := by
  have := fine_pos p;have := amp_pos (budget p);have := residual_pos p;unfold rawC;positivity
theorem costC_pos (p : Parameters) : 0 < costC p := mul_pos (positive p).2.2 (raw_pos p)

theorem finite_obs (ha : Admissible p.source S d)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    {m n r i : ℕ} (hw : Wide p m r i) (hm : 0 < m) (hn : 4096*m^2 ≤ n)
    (he : delta p S d ≤ (1/2:ℝ)^i)
    (hs : close (p.source.map S) (p.source.map T) m n) :
    p.act S d T h ^ 4 ≤ costC p*(1/2:ℝ)^i := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.sig.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have h0 : delta p T h = 0 := by unfold delta;rw [ho,sub_self]
  have h1 := h0.le.trans zero_le_one
  have h2 := he.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have h3 := obs_away ha h2 hw
  have h4 := obs_away ht h1 hw
  rw [h0,mul_zero,zero_add] at h4
  have h5 := mesh_gap (prior_budget ha h2) (prior_budget ht h1) hm hn hw.depth hs
  apply (fourth_control ha ht ho h2).trans
  rw [costC,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive p).2.2.le
  unfold Parameters.obs at h3 h4
  unfold gap rawC
  linarith only [he,h3,h4,h5,mul_le_mul_of_nonneg_left he (fine_pos p).le]

theorem needed {q a : ℕ} (hc : costC p ≤ (2:ℝ)^a)
    (ha : Admissible p.source S d)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    {m n r : ℕ} (hw : Wide p m r (a+4*q)) (hm : 0 < m) (hn : 4096*m^2 ≤ n)
    (he : delta p S d ≤ (1/2:ℝ)^a * (1/2:ℝ)^(4*q))
    (hs : close (p.source.map S) (p.source.map T) m n) :
    p.act S d T h ≤ (1/2:ℝ)^q := by
  rw [←pow_add] at he
  have hu := (finite_obs ha ht ho hw hm hn he hs).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pow_add,←mul_assoc,←mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul,
    mul_comm 4 q,pow_mul] at hu
  exact le_of_not_gt fun hg => not_lt_of_ge hu (pow_lt_pow_left₀ hg (by positivity) (by norm_num))

end Wits.Gaussian.Observe
