/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitOrders

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}

def Linear (q n : ι → ℕ) := ∃ C : ℕ, ∀ i, n i ≤ C*(q i+1)
theorem Linear.few (h : Linear q n) : Few q n := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun i => ?_⟩
  rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ n i)]
  exact_mod_cast (Nat.lt_two_pow_self (n := n i)).le.trans
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (hC i))
theorem Linear.two (h : Linear q n) : Small q (fun i => 2^n i) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => (abs_of_nonneg (by positivity : (0:ℚ) ≤ 2^n i)).trans_le
    (pow_le_pow_right₀ (by norm_num) (hC i))⟩
theorem Linear.three (h : Linear q n) : Small q (fun i => 3^n i) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨2*C,fun i => ?_⟩
  rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ 3^n i),mul_assoc,pow_mul]
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℚ) ≤ 2^2) _).trans
    (pow_le_pow_right₀ (by norm_num) (hC i))
theorem Linear.plus (h : Linear q n) (k : ℕ) : Linear q (fun i => n i+k) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C+k,fun i => by nlinarith [hC i]⟩
theorem Linear.restrict (h : Linear q n) (π : κ → ι) : Linear (q ∘ π) (n ∘ π) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => hC (π i)⟩

namespace Few
theorem small (h : Few q n) : Small q (fun i => (n i:ℚ)) := h
theorem restrict (h : Few q n) (π : κ → ι) : Few (q ∘ π) (n ∘ π) := h.small.restrict π
theorem iff : Few q n ↔ ∃ C : ℕ, ∀ i, n i ≤ 2^(C*(q i+1)) := by
  simp only [Few,Small,Nat.abs_cast]
  constructor <;> rintro ⟨C,hC⟩ <;> exact ⟨C,fun i => by exact_mod_cast hC i⟩
theorem from_le (h : Few q n) (hm : ∀ i, m i ≤ n i) : Few q m := by
  obtain ⟨C,hC⟩ := Few.iff.mp h
  exact Few.iff.mpr ⟨C,fun i => (hm i).trans (hC i)⟩
theorem plus (h : Few q n) (k : Few q m) : Few q (fun i => n i+m i) := by
  simpa only [Few,Nat.cast_add] using h.small.add k.small
theorem const (k : ℕ) : Few q (fun _ => k) := Small.const _
theorem mul (h : Few q n) (k : Few q m) : Few q (fun i => n i*m i) := by
  simpa only [Few,Nat.cast_mul] using h.small.mul k.small
theorem pow (h : Few q n) (k : ℕ) : Few q (fun i => n i^k) := by
  simpa only [Few,Nat.cast_pow] using h.small.pow k
theorem log (h : Few q n) : Linear q (fun i => Nat.log2 (n i)) := by
  obtain ⟨C,hC⟩ := Few.iff.mp h
  exact ⟨C,fun i => by simpa only [Nat.log2_eq_log_two,Nat.log_pow (by decide : (1:ℕ)<2)] using (Nat.log_monotone (b := 2) (hC i))⟩
end Few

theorem at_stage (q : ι → ℕ) : Linear q q := ⟨1,fun _ => by omega⟩

end Wits.Gaussian.BitCost
