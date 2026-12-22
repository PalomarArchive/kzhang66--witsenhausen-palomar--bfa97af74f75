/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11LatticeConstants

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open TableBound

theorem achievable (p : Parameters) (hk : 0.1 ≤ p.k) (hu : p.k ≤ 0.5) :
    p.optimum < min (25*p.k^2/4) (25/29) := by
  obtain ⟨h1,h2,h3,h4⟩ := lattice_bells
  have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
  have h5 : 0.01 ≤ p.k^2 := by nlinarith
  have h6 : p.k^2 ≤ 0.25 := by nlinarith
  rcases le_total p.k 0.3 with hl|hl
  · have h7 : p.k^2 ≤ 0.09 := by nlinarith
    have hv := Stage.refined_upper p.source (by norm_num : (0:ℝ)<7.5) p.Kpos
    apply hv.trans_lt
    have ha := mul_le_mul_of_nonneg_left hpi (Resolution.bell_pos (7.5/2)).le
    have hb := Resolution.mills (by norm_num : (0:ℝ) ≤ 7.5)
    unfold Wide.decodeLoss
    exact lt_min (by linarith only [ha,hb,h1,h2,h5]) (by linarith only [ha,hb,h1,h2,h7])
  have h7 : 0.09 ≤ p.k^2 := by nlinarith
  have hv := Stage.refined_upper p.source (by norm_num : (0:ℝ)<5.2) p.Kpos
  apply hv.trans_lt
  have ha := mul_le_mul_of_nonneg_left hpi (Resolution.bell_pos (5.2/2)).le
  have hb := Resolution.mills (by norm_num : (0:ℝ) ≤ 5.2)
  unfold Wide.decodeLoss
  exact lt_min (by linarith only [ha,hb,h3,h4,h7]) (by linarith only [ha,hb,h3,h4,h6])

end Wits.Gaussian.V11
