/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Program
public import Wits.GridIntervals

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

structure Name (x : ℝ) where
  read : ℚ → ℚ
  ok : ∀ {ε : ℚ}, 0 < ε → |(read ε:ℝ)-x| ≤ ε

variable {x y : ℝ}

def depth (ε : ℚ) := Nat.log2 ⌈1/ε⌉₊+1

theorem deep {ε : ℚ} (he : 0 < ε) : (1/2:ℝ)^(depth ε) ≤ ε := by
  have h : 1/ε ≤ ((2:ℕ)^(depth ε):ℚ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.lt_log2_self (n := ⌈1/ε⌉₊)).le
  rw [one_div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (div_le_iff₀ he).mp h

def supply (f : ℕ → ℚ) (ok : ∀ n, |(f n:ℝ)-x| ≤ (1/2:ℝ)^n) : Name x :=
  ⟨fun ε => f (depth ε),fun he => (ok _).trans (deep he)⟩

namespace Name
def fixed (r : ℚ) : Name (r:ℝ) :=
  ⟨fun _ => r,fun he => by simp only [sub_self,abs_zero]; exact_mod_cast he.le⟩

def num (r : ℕ) : Name (r:ℝ) :=
  ⟨fun _ => r,fun he => by simp only [Rat.cast_natCast,sub_self,abs_zero];exact_mod_cast he.le⟩

def minus (a : Name x) : Name (-x) :=
  ⟨fun ε => -a.read ε,by
    intro ε he
    rw [Rat.cast_neg,neg_sub_neg,abs_sub_comm]
    exact a.ok he⟩

def plus (a : Name x) (b : Name y) : Name (x+y) :=
  ⟨fun ε => a.read (ε/2)+b.read (ε/2),by
    intro ε he
    rw [Rat.cast_add,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add (a.ok (half_pos he)) (b.ok (half_pos he))).trans
    push_cast;linarith⟩

def high (a : Name x) (b : Name y) : Name (max x y) :=
  ⟨fun ε => max (a.read ε) (b.read ε),by
    intro ε he
    rw [Rat.cast_max]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (a.ok he) (b.ok he))⟩

def low (a : Name x) (b : Name y) : Name (min x y) :=
  ⟨fun ε => min (a.read ε) (b.read ε),by
    intro ε he
    rw [Rat.cast_min]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (a.ok he) (b.ok he))⟩

def magnitude (a : Name x) : Name |x| :=
  ⟨fun ε => |a.read ε|,by
    intro ε he
    rw [Rat.cast_abs]
    exact (abs_abs_sub_abs_le _ _).trans (a.ok he)⟩

def cap (a : Name x) : ℚ := |a.read 1|+1
theorem capped (a : Name x) : |x| ≤ (a.cap:ℝ) := by
  have hh := abs_sub_abs_le_abs_sub x (a.read 1:ℝ)
  rw [abs_sub_comm] at hh
  unfold cap;push_cast
  have h := a.ok (ε := 1) zero_lt_one
  rw [Rat.cast_one] at h
  linarith
theorem cap_pos (a : Name x) : 0 < a.cap := by unfold cap;positivity

end Name

end Wits.Gaussian.Oracle
