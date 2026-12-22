/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitFraction

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}

variable {x y : ℚ} {a b : ℕ}
inductive Binary : (ℚ → ℚ → ℚ) → Prop
  | add : Binary (·+·)
  | sub : Binary (·-·)
  | mul : Binary (·*·)
  | div : Binary (·/·)
  | lo : Binary min
  | hi : Binary max

theorem Binary.fits {op : ℚ → ℚ → ℚ} (hg : Binary op)
    (h : Fits x a) (k : Fits y b) : Fits (op x y) (a+b+1) := by
  have hx := h.mono (by omega : a ≤ a+b+1)
  have hy := k.mono (by omega : b ≤ a+b+1)
  cases hg with
  | add => exact h.add k
  | sub => simpa only [sub_eq_add_neg] using h.add k.neg
  | mul => exact (h.mul k).mono (by omega)
  | div => simpa only [div_eq_mul_inv] using (h.mul k.inv).mono (by omega : a+b ≤ a+b+1)
  | lo => rcases min_choice x y with he|he <;> rw [he] <;>assumption
  | hi => rcases max_choice x y with he|he <;> rw [he] <;>assumption

theorem Fits.of_abs (h : |x| ≤ 2^a) (z : ℤ) (he : x = z) : Fits x a := by
  subst x
  exact Fits.integer (by exact_mod_cast h)
theorem Fits.nat (j : ℕ) : Fits (j:ℚ) j := by
  refine Fits.of_abs ?_ (j:ℤ) (by simp)
  rw [Nat.abs_cast]
  exact_mod_cast (Nat.lt_two_pow_self (n := j)).le

theorem Fits.pow (h : Fits x a) (j : ℕ) : Fits (x^j) (a*j) := by
  induction j with
  | zero => simpa using (Fits.integer (a := 0) (z := 1) (by simp))
  | succ j ih => rw [pow_succ,Nat.mul_succ];exact ih.mul h

theorem Fits.sum (s : Finset α) (f : α → ℚ) (hf : ∀ j ∈ s, Fits (f j) a) :
    Fits (∑ j ∈ s, f j) (s.card*(a+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Fits.nat 0)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,add_mul,one_mul]
    exact ((hf j (Finset.mem_insert_self _ _)).add (ih
      (fun x hx => hf x (Finset.mem_insert_of_mem hx)))).mono (by omega)

inductive Unary : (ℚ → ℚ) → Prop
  | neg : Unary Neg.neg
  | abs : Unary abs
  | inv : Unary Inv.inv
  | floor : Unary (fun x => (⌊x⌋:ℚ))
  | ceil : Unary (fun x => (⌈x⌉₊:ℚ))
  | nat : Unary (fun x => (⌊x⌋₊:ℚ))

theorem Unary.fits {op : ℚ → ℚ} (hg : Unary op) (h : Fits x a) :
    Fits (op x) (a+1) := by
  have hx := h.abs_le
  have hu : (1:ℚ) ≤ 2^a := one_le_pow₀ (by norm_num)
  cases hg with
  | neg => exact h.neg.mono (by omega)
  | abs => exact h.abs.mono (by omega)
  | inv => exact h.inv.mono (by omega)
  | floor =>
    refine Fits.of_abs ?_ ⌊x⌋ rfl
    rw [pow_succ,abs_le]
    constructor <;>linarith [Int.floor_le x,Int.lt_floor_add_one x,(abs_le.mp hx).1,(abs_le.mp hx).2]
  | ceil =>
    refine Fits.of_abs ?_ (⌈x⌉₊:ℤ) (by simp)
    rw [Nat.abs_cast,pow_succ]
    have hh := Nat.ceil_lt_add_one (abs_nonneg x)
    have he : (⌈x⌉₊:ℚ) ≤ ⌈|x|⌉₊ := Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))
    linarith
  | nat =>
    refine Fits.of_abs ?_ (⌊x⌋₊:ℤ) (by simp)
    rw [Nat.abs_cast,pow_succ]
    have he : (⌊x⌋₊:ℚ) ≤ ⌊|x|⌋₊ := Nat.cast_le.mpr (Nat.floor_mono (le_abs_self _))
    linarith [Nat.floor_le (abs_nonneg x)]

end Wits.Gaussian.BitCost
