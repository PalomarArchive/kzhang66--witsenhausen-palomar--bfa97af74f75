/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxPrice
public import Wits.StageUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open TableBound
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

theorem lattice_prices :
    phiHigh 375000 ≤ 400000000000 ∧ phiHigh 750000 ≤ 1000000000 ∧
    phiHigh 260000 ≤ 14000000000000 ∧ phiHigh 520000 ≤ 1000000000 := by
  decide +kernel

theorem from_high (u q : ℤ) (h : phiHigh u ≤ q) (x : ℝ)
    (he : val u = x) :
    bell x ≤ (q:ℝ)/1000000000000000 := by
  have h1 := (bell_hi u).trans (Int.cast_le.mpr h)
  rw [he] at h1
  norm_num [TableBound.P,prec] at h1
  linarith

theorem lattice_bells :
    bell (7.5/2) ≤ 0.0004 ∧ bell 7.5 ≤ 0.000001 ∧
    bell (5.2/2) ≤ 0.014 ∧ bell 5.2 ≤ 0.000001 := by
  obtain ⟨h1,h2,h3,h4⟩ := lattice_prices
  refine ⟨?_,?_,?_,?_⟩
  · exact (from_high _ _ h1 _ (by norm_num [val,unit])).trans (by norm_num)
  · exact (from_high _ _ h2 _ (by norm_num [val,unit])).trans (by norm_num)
  · exact (from_high _ _ h3 _ (by norm_num [val,unit])).trans (by norm_num)
  · exact (from_high _ _ h4 _ (by norm_num [val,unit])).trans (by norm_num)

end Wits.Gaussian.V11
