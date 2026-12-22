/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Dcoeff

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

theorem telescope_bound {F : ℕ → ℝ} (h : Summable F) (hM : 0 ≤ M)
    (hh : ∀ n : ℕ, F n * (2+(n:ℝ))^2 ≤ M) :
    (∑' n : ℕ, F n) ≤ M := by
  have ht (n : ℕ) : F n ≤ M/(1+(n:ℝ))-M/(1+((n+1:ℕ):ℝ)) := by
    refine ((le_div_iff₀ (by positivity)).mpr (hh n)).trans ?_
    push_cast
    rw [show 1+((n:ℝ)+1)=2+(n:ℝ) by ring]
    have he : M/(1+(n:ℝ))-M/(2+(n:ℝ)) = M/((1+(n:ℝ))*(2+(n:ℝ))) := by
      field_simp
      ring
    rw [he,sq]
    exact div_le_div_of_nonneg_left hM (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply le_of_tendsto h.hasSum.tendsto_sum_nat
  refine .of_forall fun n => ?_
  refine le_trans (Finset.sum_le_sum (s := Finset.range n) (fun i _ => ht i)) ?_
  rw [Finset.sum_range_sub' (fun i : ℕ => M/(1+(i:ℝ)))]
  simp only [Nat.cast_zero,add_zero,div_one]
  exact sub_le_self _ (by positivity)

end Wits.Gaussian.V14
