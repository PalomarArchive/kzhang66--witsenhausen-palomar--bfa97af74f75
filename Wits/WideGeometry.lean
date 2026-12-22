/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionMills

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 300000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def lattice (w t x : ℝ) := w*((⌊x/w+t⌋:ℝ) + 1/2 - t)
theorem residual (hw : 0 < w) (t x : ℝ) :
    lattice w t x - x = w*(1/2-Int.fract (x/w+t)) := by
  unfold lattice Int.fract
  linear_combination mul_div_cancel₀ x hw.ne'

theorem half_width (hw : 0 < w) (t x : ℝ) :
    |lattice w t x - x| ≤ w/2 := by
  rw [residual hw,abs_mul,abs_of_pos hw]
  have hh : |1/2-Int.fract (x/w+t)| ≤ 1/2 := abs_le.mpr (by
    constructor <;> linarith [Int.fract_nonneg (x/w+t),Int.fract_lt_one (x/w+t)])
  exact (mul_le_mul_of_nonneg_left hh hw.le).trans_eq (by ring)

theorem decoded (hw : 0 < w) (t x : ℝ) (hz : |z| < w/2) :
    lattice w t (lattice w t x + z) = lattice w t x := by
  let m := ⌊x/w+t⌋
  have hh : ⌊(lattice w t x+z)/w+t⌋ = m := by
    have he : (lattice w t x+z)/w+t = m+1/2+z/w := by
      rw [add_div,lattice,mul_div_cancel_left₀ _ hw.ne']
      unfold m
      ring
    rw [he,Int.floor_eq_iff]
    have hu := (div_lt_iff₀ hw).mpr (by linarith [(abs_lt.mp hz).2] : z < (1/2)*w)
    have hl := (lt_div_iff₀ hw).mpr (by linarith [(abs_lt.mp hz).1] : -(1/2)*w < z)
    constructor <;>linarith
  rw [lattice,hh]
  rfl

end Wits.Gaussian.Wide


