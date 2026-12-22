/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Strictness

@[expose] public section
/- The S2 convention on open pieces is cos(n arccos(z)). Endpoints are
   assigned to the next piece. The origin is set to zero. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Reference
set_option maxHeartbeats 900000

def cheb : ℕ → List ℝ → ℝ → ℝ
| _, [], _ => 0
| n, a::as, z => a * Real.cos ((n:ℝ)*Real.arccos z) + cheb (n+1) as z

def size : List ℝ → ℝ
| [] => 0
| a::as => |a| + size as

theorem cheb_abs (as : List ℝ) (n : ℕ) (z : ℝ) : |cheb n as z| ≤ size as := by
  induction as generalizing n with
  | nil => simp [size,cheb]
  | cons a as ih =>
    rw [cheb,size]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (ih _)

theorem cheb_cont (as : List ℝ) (n : ℕ) : Continuous (cheb n as) := by
  induction as generalizing n with
  | nil => exact continuous_const
  | cons a as ih =>
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul Real.continuous_arccos))).add (ih _)

abbrev Piece := ℝ × ℝ × List ℝ

def branch (p : Piece) (x : ℝ) :=
  cheb 0 p.2.2 ((2*x-p.1-p.2.1)/(p.2.1-p.1))

def choose (t : ℝ) : List Piece → ℝ → ℝ
| [], _ => t
| p::ps, x => if x < p.2.1 then branch p x else choose t ps x

def odd (t : ℝ) (ps : List Piece) (x : ℝ) :=
  if x = 0 then 0 else if 0 < x then choose t ps x else -choose t ps (-x)

def valid : List Piece → Prop
| [] => True
| p::ps => size p.2.2 ≤ 76 ∧ p.2.1 ≤ 70.5 ∧ valid ps

theorem choose_meas (t : ℝ) (ps : List Piece) : Measurable (choose t ps) := by
  induction ps with
  | nil => exact measurable_const
  | cons p ps ih =>
    have hc : Continuous (branch p) :=
      (cheb_cont _ _).comp (show Continuous (fun x : ℝ => (2*x-p.1-p.2.1)/(p.2.1-p.1)) by fun_prop)
    exact Measurable.ite measurableSet_Iio hc.measurable ih

theorem odd_meas (t : ℝ) (ps : List Piece) : Measurable (odd t ps) := by
  have hm := choose_meas t ps
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioi hm (hm.comp measurable_neg).neg)

theorem choose_abs {t : ℝ} (ht : |t| ≤ 76) {ps : List Piece} (hp : valid ps)
    (x : ℝ) : |choose t ps x| ≤ 76 := by
  induction ps with
  | nil => exact ht
  | cons p ps ih =>
    rw [choose]
    split
    · exact (cheb_abs _ _ _).trans hp.1
    · exact ih hp.2.2

theorem odd_abs {t : ℝ} (ht : |t| ≤ 76) {ps : List Piece} (hp : valid ps)
    (x : ℝ) : |odd t ps x| ≤ 76 := by
  unfold odd
  split_ifs
  · norm_num
  · exact choose_abs ht hp x
  · rw [abs_neg]; exact choose_abs ht hp _

theorem odd_tail (t : ℝ) {ps : List Piece} (hp : valid ps) (x : ℝ) (hx : 70.5 < x) :
    odd t ps x = t := by
  rw [odd,if_neg (by linarith : x ≠ 0),if_pos (by linarith : 0 < x)]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [choose,if_neg (not_lt.mpr (hp.2.1.trans hx.le))]
    exact ih hp.2.2

end Wits.Gaussian.Reference
