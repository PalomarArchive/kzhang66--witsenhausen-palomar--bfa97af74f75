/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseCell

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

def number (n : ℕ) (W t : ℝ) := ⌈(n:ℝ)*t/W⌉₊

theorem divide_power {n : ℕ} (hn : 0 < n) (hw : 0 < w) (ht : 0 < x) :
    0 < number n w x ∧
    (number n w x : ℝ)*(x/(number n w x:ℝ))^5 ≤ x*(w/(n:ℝ))^4 := by
  have hp : 0 < number n w x := Nat.ceil_pos.mpr (by positivity)
  have hs : x/(number n w x:ℝ) ≤ w/(n:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm x,mul_comm w]
    exact (div_le_iff₀ hw).mp (Nat.le_ceil _)
  refine ⟨hp,?_⟩
  rw [pow_succ',←mul_assoc,mul_div_cancel₀ _ (by positivity : (number n w x:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 4) ht.le

theorem allocation {ι : Type} {n : ℕ} (s : Finset ι) (z : ι → ℝ)
    (hn : 0 < n) (hw : 0 < w) (ht : ∀ i ∈ s, 0 < z i) (hz : ∑ i ∈ s, z i = w) :
    (∀ i ∈ s, 0 < number n w (z i)) ∧
    (∑ i ∈ s, number n w (z i)) ≤ n+s.card ∧
    (∑ i ∈ s, (number n w (z i):ℝ)*(z i/(number n w (z i):ℝ))^5) ≤ w^5/(n:ℝ)^4 := by
  refine ⟨fun i hi => (divide_power hn hw (ht i hi)).1,?_,?_⟩
  · have hq := Finset.sum_le_sum (s := s)
      (fun i hi => (Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*z i/w by
        have := ht i hi;positivity)).le)
    rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,hz,
      mul_div_cancel_right₀ _ hw.ne',Finset.sum_const,nsmul_eq_mul,mul_one,←Nat.cast_sum] at hq
    unfold number
    exact_mod_cast hq
  apply (Finset.sum_le_sum (s := s) (fun i hi => (divide_power hn hw (ht i hi)).2)).trans
  rw [← Finset.sum_mul,hz]
  exact le_of_eq (by ring)
end Inverse

end Wits.Gaussian.V13
