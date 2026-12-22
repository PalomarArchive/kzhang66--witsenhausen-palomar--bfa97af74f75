/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackBudget
public import Wits.V13PackNarrow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem wide_original (p q : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2)
    (hs : 1 ≤ p.σ) (hq : q.σ = 1) : 0.9 ≤ M q (4*a) ∧ M q (4*a) ≤ M p (4*a) := by
  have hn := medium q ha ha2 hq.ge
  exact ⟨by linarith,M_noise (by positivity) (hq.le.trans hs)⟩

theorem lower_original {T : ℝ → ℝ} (ha : 0 < a) (ha2 : 16 ≤ a^2)
    (he : a^2 = Real.log (1/p.k)) (ht : Admissible p.source T (p.fit T))
    (ho : p.cost T (p.fit T) = p.optimum) :
    (1-4*tau a)*M p (4*a)+B p T/(2*p.k^2) ≤
      loss a^2/(1+16*p.k^2)*M p (4*a)+B p T/(2*p.k^2) ∧
    loss a^2/(1+16*p.k^2)*M p (4*a)+B p T/(2*p.k^2) ≤ p.optimum/p.k^2 := by
  have hh := (choices ha ha2).2.2.1
  have hp : 0 < sep a := by linarith
  have hk := p.Kpos
  have hc : 0 < C (p.k^2) 1 := by linarith [fee_one hk (show (0:ℝ)<1 by norm_num)]
  obtain ⟨h1,h2⟩ := sep_tail ha ha2
  rw [Wide.scale p.hk he] at h1
  have hu := (C7 ht ho (show (0:ℝ)<1 by norm_num) (show 2*1 < sep a by linarith)
    (show 0 < (sep a)^2/2 by positivity) (by linarith)
    (show (0:ℝ)<1 by norm_num)
    (show sep a^2/4 = min (sep a^2/2/2) (sep a^2/4) by
      rw [show sep a^2/2/2 = sep a^2/4 by ring,min_self])).1
  rw [cost_as_cap p hp] at hu
  have hM := (M_pos p (show 0 < 4*a by positivity)).le
  refine ⟨add_le_add (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 1+16*p.k^2)).mpr (sharp_constant ha ha2 he)) hM) le_rfl, (add_le_add ?_ le_rfl).trans hu⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (sharp_lower p ha ha2) (by positivity)).trans
    (div_le_div_of_nonneg_left (M_pos p hp).le hc (fee_le _ hk.le))
end Wits.Gaussian.V13.Fin.Pack
