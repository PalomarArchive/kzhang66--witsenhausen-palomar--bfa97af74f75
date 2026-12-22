/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndBlend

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

theorem product_control {a b c d x y z t : ℝ} (hab : |a-b| ≤ x) (hcd : |c-d| ≤ y)
    (hb : |b| ≤ z) (hc : |c| ≤ t) : |a*c-b*d| ≤ x*t + z*y := by
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hab hc (abs_nonneg _) ((abs_nonneg _).trans hab))
    (mul_le_mul hb hcd (abs_nonneg _) ((abs_nonneg _).trans hb))

theorem fee_lip (h : Matches a p) (q : ℕ)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (hd : |x-y| ≤ δ) (he : |u-v| ≤ δ) :
    |fee p ((output h).U q) x u - fee p ((output h).U q) y v| ≤ (feeSlope a L:ℝ)*δ := by
  have hL : 0 ≤ L := by exact_mod_cast (abs_nonneg _).trans hx
  have hm : (0:ℝ) ≤ densitySlope a L := by
    have h₁ := peak_pos a
    exact_mod_cast (show 0 ≤ densitySlope a L by unfold densitySlope;positivity)
  have hh : (0:ℝ) ≤ lipTop a (8*L) := by exact_mod_cast (lipTop_pos a hL).le
  have ha := (gaussian_lip h hx hy).trans (mul_le_mul_of_nonneg_left hd hm)
  have hb := (joint_bill h q hx hy hu hv).trans (mul_le_mul_of_nonneg_left (add_le_add hd he) hh)
  have hc : |dens p y| ≤ peak a := by
    rw [abs_of_pos (Expansion.positive _ _)]
    exact height_bound h y
  apply (product_control ha hb hc (bill_top h q hx hu)).trans
  rw [feeSlope,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat]
  exact le_of_eq (by ring)

theorem fee_cont (h : Matches a p) (q : ℕ) (x y u v : ℝ) :
    Continuous (fun z => fee p ((output h).U q) (mix x y z) (mix u v z)) := by
  have hc : Continuous (dens p) := continuous_iff_continuousAt.mpr fun t =>
    (Expansion.density_diff p t).continuousAt
  obtain ⟨B,hb⟩ := response_exists (p := p) (signal_sq ((output h).along.adm q))
  have hg := hb.smooth
  unfold fee Knots.bill row mix
  fun_prop

end Wits.Gaussian.V13.Design.Mesh
