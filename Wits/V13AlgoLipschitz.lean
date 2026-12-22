/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoFactors
public import Wits.AnalyticCutoff

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

theorem third_cap (i : ℕ) (hi : i ≤ 4) :
    (∫ z : ℝ, |z|^i ∂noise) ≤ 4 := by
  have he : (∫ z : ℝ, 1+z^4 ∂noise) = 4 := by
    rw [integral_add (integrable_const _) (Transfer.noise_int 4),integral_const,
      probReal_univ,one_smul,Transfer.noise_four]
    norm_num
  rw [←he]
  exact integral_mono (by simpa only [abs_pow] using (Transfer.noise_int i).abs)
    ((integrable_const _).add (Transfer.noise_int 4)) (fun z => by
      rcases le_total |z| 1 with h|h
      · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      have hh := pow_le_pow_right₀ h hi
      rw [Even.pow_abs (by decide : Even 4)] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one))

def lipTop (a : Plant) (t : ℚ) : ℚ :=
  let c := 3*t+2*stageLimit a+2
  1+2*(Oracle.size a.k)^2*t+((4*4+4*c*4)+((4+c^2)*4+2*c))

theorem lipTop_bound (h : Matches a p) {t : ℚ} (ht : 0 ≤ t) :
    Cutoff.H (p.k^2) t (stageLimit a) ≤ (lipTop a t:ℝ) := by
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  have hh : (0:ℝ) < stageLimit a := by exact_mod_cast stageLimit_pos a
  have hk := p.hk
  have hg := (le_abs_self p.k).trans h.k.bound
  rw [Cutoff.H_polynomial]
  simp only [lipTop]
  push_cast
  gcongr
  all_goals first | exact hg | apply third_cap; decide

end Wits.Gaussian.V13.Knots.Algo
