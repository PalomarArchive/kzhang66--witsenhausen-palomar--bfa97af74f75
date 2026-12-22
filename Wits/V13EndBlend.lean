/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndDensity
public import Wits.V13EndBill

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

def mix (x y z : ℝ) := x+(y-x)*z

theorem mix_alt (x y z : ℝ) : mix x y z = (1-z)*x+z*y := by unfold mix;ring

theorem mix_in (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : z ∈ Icc (0:ℝ) 1) :
    |mix x y z| ≤ M := by
  rw [mix_alt]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hz.2))
    (mul_le_mul_of_nonneg_left hy hz.1)).trans
  exact le_of_eq (by ring)

theorem mix_close (hx : |x-x'| ≤ δ) (hy : |y-y'| ≤ δ) (hz : z ∈ Icc (0:ℝ) 1) :
    |mix x y z - mix x' y' z| ≤ δ := by
  rw [show mix x y z - mix x' y' z = mix (x-x') (y-y') z by unfold mix;ring]
  exact mix_in hx hy hz

def market (a : Plant) (L : ℚ) : ℚ := peak a * billTop a L

def feeSlope (a : Plant) (L : ℚ) : ℚ :=
  densitySlope a L * billTop a L + peak a * (2*lipTop a (8*L))

theorem lipTop_pos (a : Plant) (hL : 0 ≤ L) : 0 < lipTop a (8*L) := by
  have h := stageLimit_pos a
  unfold lipTop
  dsimp only
  positivity

theorem billTop_pos (a : Plant) (L : ℚ) : 0 < billTop a L := by
  unfold billTop
  positivity

theorem feeSlope_pos (a : Plant) (hL : 0 ≤ L) : 0 < feeSlope a L := by
  have hh := peak_pos a
  have hb := billTop_pos a L
  have hl := lipTop_pos a hL
  unfold feeSlope densitySlope
  positivity

noncomputable def fee (p : Parameters) (A : ℝ → ℝ) (x u : ℝ) := dens p x * Knots.bill p A x u

theorem fee_bound (h : Matches a p) (q : ℕ) (hx : |x| ≤ L) (hu : |u| ≤ L) :
    |fee p ((output h).U q) x u| ≤ market a L := by
  rw [fee,abs_mul,abs_of_pos (Expansion.positive p x),market,Rat.cast_mul]
  exact mul_le_mul (height_bound h x) (bill_top h q hx hu) (abs_nonneg _)
    (by exact_mod_cast (peak_pos a).le)

end Wits.Gaussian.V13.Design.Mesh
