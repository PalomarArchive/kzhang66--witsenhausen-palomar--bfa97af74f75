/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxArea

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
def unit : ℕ := 100000
def prec : ℕ := 1000000000000000
def den (j : ℕ) := (2*unit^2)^j*j.factorial
def root := den 100 * (201:ℕ).factorial
def factor (d : Bool) (j : ℕ) := if d then 2*j+1 else 1
def digit (d : Bool) (x j : ℕ) :=
  (root/(den j * factor d j)) * x^(2*j) * (if d then x else unit)
def scale := root*unit
def point (x : ℕ) := (x:ℝ)/unit

theorem unit_pos : 0 < unit := by decide
theorem prec_pos : 0 < prec := by decide
theorem den_pos (i : ℕ) : 0 < den i := by
  have := unit_pos
  unfold den;positivity
theorem root_pos : 0 < root := Nat.mul_pos (den_pos _) (Nat.factorial_pos _)
theorem scale_pos : 0 < scale := Nat.mul_pos root_pos unit_pos
theorem point_nn (x : ℕ) : 0 ≤ point x := by unfold point;positivity

theorem clears (d : Bool) {i : ℕ} (hi : i ≤ 100) : den i * factor d i ∣ root := by
  apply Nat.mul_dvd_mul
  · exact Nat.mul_dvd_mul (pow_dvd_pow _ hi) (Nat.factorial_dvd_factorial hi)
  cases d
  · exact one_dvd _
  exact Nat.dvd_factorial (by omega : 0 < 2*i+1) (by omega : 2*i+1 ≤ 201)

theorem digit_eq (d : Bool) (x : ℕ) {i : ℕ} (hi : i ≤ 100) :
    (digit d x i:ℝ) = scale * element d i (point x) := by
  let a := root/(den i * factor d i)
  have he : (root:ℝ) = (a:ℝ) * den i * factor d i := by
    exact_mod_cast (by rw [mul_assoc];exact (Nat.div_mul_cancel (clears d hi)).symm :
      root = a * den i * factor d i)
  have hu : 0 < (unit:ℝ) := by exact_mod_cast unit_pos
  have hd : (digit d x i:ℝ) =
      (a:ℝ) * (x:ℝ)^(2*i) * (if d then (x:ℝ) else (unit:ℝ)) := by
    unfold digit
    simp only [a,Nat.cast_mul,Nat.cast_pow,apply_ite Nat.cast]
  rw [hd,scale,Nat.cast_mul,he]
  cases d <;> simp only [factor,element,point,baseTerm,den,Bool.false_eq_true,if_true,if_false,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,mul_pow,div_pow,← pow_mul] <;>
    field_simp <;> ring

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accum f i + f i

def even (d : Bool) (x : ℕ) := accum (fun i => digit d x (2*i)) 50
def odd (d : Bool) (x : ℕ) := accum (fun i => digit d x (2*i+1)) 50
def bottom (d : Bool) (x : ℕ) := even d x-odd d x
def top (d : Bool) (x : ℕ) := bottom d x+digit d x 100

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : (accum f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,Nat.cast_add,ih,Finset.sum_range_succ]

theorem approx_eq (d : Bool) (x : ℕ) :
    (even d x:ℝ) - odd d x = scale*approx d 50 (point x) := by
  rw [even,odd,accum_eq,accum_eq,approx,mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => digit_eq d x (by have := mem_range.mp hi;omega)
  exact Finset.sum_congr rfl fun i hi => digit_eq d x (by have := mem_range.mp hi;omega)

theorem unnorm_nn (d : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ unnorm d x := by
  cases d
  · exact (Real.exp_pos _).le
  exact intervalIntegral.integral_nonneg_of_forall hx (fun _ => (Real.exp_pos _).le)

theorem int_bounds (d : Bool) (x : ℕ) :
    (bottom d x:ℝ) ≤ scale*unnorm d (point x) ∧ scale*unnorm d (point x) ≤ top d x := by
  have hp : 0 ≤ (scale:ℝ) := by positivity
  obtain ⟨hl,hh⟩ := approx_bounds d 50 (point_nn x)
  have hs : (even d x:ℝ)-odd d x ≤ (bottom d x:ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show even d x ≤ bottom d x + odd d x by unfold bottom;omega)
  constructor
  · rcases le_total (odd d x) (even d x) with h|h
    · rw [bottom,Nat.cast_sub h,approx_eq]
      exact mul_le_mul_of_nonneg_left hl hp
    rw [bottom,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg hp (unnorm_nn d (point_nn x))
  rw [top,Nat.cast_add,digit_eq d x le_rfl]
  rw [approx_eq] at hs
  exact (mul_le_mul_of_nonneg_left hh hp).trans (by rw [mul_add];exact add_le_add hs le_rfl)

end Wits.Gaussian.TableBound
