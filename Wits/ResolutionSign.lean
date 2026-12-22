/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionWidth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {N i : ℕ} {x : ℝ}
theorem q_edge (hN : 2 ≤ N) : (N:ℝ)*TableBound.Q (edge N) ≤ 1/2 := by
  obtain ⟨hp,_,he⟩ := edge_rules hN
  have h := mul_le_mul_of_nonneg_left (tail_half hp.le) (Nat.cast_nonneg (α:=ℝ) N)
  rw [he,← mul_assoc,mul_one_div_cancel (by positivity : (N:ℝ) ≠ 0)] at h
  exact h.trans (by norm_num)

theorem last_avg (hN : 2 ≤ N) (hi : i < N) (hx : x ∈ cell N i) (hb : edge N ≤ x) :
    0 ≤ avg N i := by
  have h₁ : (N:ℝ)*F x < i+1 := by simpa only [Nat.cast_add,Nat.cast_one] using
    (show (N:ℝ)*F x < (↑(i+1:ℕ):ℝ) from hx.1)
  have h₂ := mul_le_mul_of_nonneg_left (F_strict.monotone hb) (Nat.cast_nonneg N)
  rw [F] at h₂
  have h₃ : (N:ℝ) < i+2 := by linarith only [q_edge hN,h₂,h₁]
  have h₄ : N < i+2 := by exact_mod_cast h₃
  apply le_avg hi
  intro y hy
  have h₅ : (i:ℝ) ≤ N*F y := le_of_not_gt hy.2
  rw [← F_strict.le_iff_le,F_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
  have he : (N:ℝ) ≤ 2*i := by exact_mod_cast (show N ≤ 2*i by omega)
  linarith

theorem first_avg (hN : 2 ≤ N) (hi : i < N) (hx : x ∈ cell N i) (hb : x ≤ -edge N) :
    avg N i ≤ 0 := by
  have h₁ : (i:ℝ) ≤ N*F x := le_of_not_gt hx.2
  have h₂ := mul_le_mul_of_nonneg_left (F_strict.monotone hb) (Nat.cast_nonneg N)
  rw [F_flip] at h₂
  have h₃ : (i:ℝ) < 1 := by linarith only [h₁,h₂,q_edge hN]
  have h₄ : i < 1 := by exact_mod_cast h₃
  apply avg_le hi
  intro y hy
  have h₅ : (N:ℝ)*F y < (↑(i+1:ℕ):ℝ) := hy.1
  rw [← F_strict.le_iff_le,F_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
  have he : (2:ℝ)*(i+1:ℕ) ≤ N := by exact_mod_cast (show 2*(i+1) ≤ N by omega)
  linarith

theorem tail_dist (hN : 2 ≤ N) (hi : i < N) (hx : x ∈ cell N i) (hb : edge N ≤ |x|) :
    |x-avg N i| ≤ |x| := by
  have h := abs_le.mp (avg_bound hN hi)
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at hb ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (h.2.trans hb))]
    linarith only [last_avg hN hi hx hb]
  rw [abs_of_nonpos hp] at hb ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr (by linarith [h.1]))]
  linarith only [first_avg hN hi hx (by linarith)]

end Wits.Gaussian.Resolution
