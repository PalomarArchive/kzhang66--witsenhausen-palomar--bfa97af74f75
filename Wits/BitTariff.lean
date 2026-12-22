/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitBill

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}
variable {l N : ι → ℕ} {v : ι → ℤ → ℚ} {u : ι → ℚ}
variable {M : ℕ → ℕ}

variable {x y z t : ℕ}

theorem block_mono (h : x ≤ y) : block x ≤ block y := by unfold block;gcongr
theorem tariff_mono (h : x ≤ y) : tariff x ≤ tariff y :=
  Nat.mul_le_mul h (block_mono h)
theorem tariff_plus (x y : ℕ) : tariff x + tariff y ≤ tariff (x+y) := by
  unfold tariff
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (block_mono (by omega)))
    (Nat.mul_le_mul_left _ (block_mono (by omega)))
theorem tariff_many (x y : ℕ) : x * tariff y ≤ tariff (x*y) := by
  cases x
  · simp [tariff]
  unfold tariff
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ (block_mono (Nat.le_mul_of_pos_left _ (by omega)))

theorem collect (h : t ≤ tariff x) (hy : x+y ≤ z) :
    t + y*block z ≤ tariff z := by
  have hx : x ≤ z := by omega
  have he : t ≤ x*block z := h.trans (Nat.mul_le_mul_left _ (block_mono hx))
  calc
    _ ≤ x*block z + y*block z := Nat.add_le_add he (le_refl _)
    _ ≤ tariff z := by rw [← add_mul]; exact Nat.mul_le_mul_right (block z) hy

theorem collect_one (h : t ≤ tariff x) : t + block (x+1) ≤ tariff (x+1) := by
  simpa using collect h (show x+1 ≤ x+1 from le_rfl)

theorem allowance {p d : ℕ} (h : x+y < z) (hd : p+1 ≤ d) :
    x+y^p ≤ z^d := by
  have hz : 1 ≤ z := by omega
  have hy := Nat.pow_le_pow_left (by omega : y ≤ z) p
  have hu := Nat.pow_le_pow_right hz hd
  rw [pow_succ] at hu
  have he : 1 ≤ z^p := one_le_pow₀ hz
  have hf : x+1 ≤ z := by omega
  exact (show x+y^p ≤ z^p*z from by
    nlinarith [Nat.mul_le_mul_left (z^p) hf]).trans hu

theorem collect_loop {a b u v w : ℕ}
    (h : u+v+a*w+(a+1) ≤ b) :
    tariff u+tariff v+a*tariff w+(a+1)*block b ≤ tariff b :=
  collect ((Nat.add_le_add (tariff_plus u v) (tariff_many a w)).trans (tariff_plus _ _)) h

theorem Few.tariffBound (h : Few q n) :
    Few q (fun i => tariff (n i)) :=
  h.mul ((Few.const 32768).mul ((h.plus (Few.const 8)).pow 4))

end Wits.Gaussian.BitCost
