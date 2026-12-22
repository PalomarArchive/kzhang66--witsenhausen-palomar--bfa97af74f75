/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Dbound
public import Wits.V14Dseries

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

theorem algebraic_sum (p : Parameters) (hq : 0 ≤ q) : totalBands p q ≤ 2*amplitude p q := by
  have h0 := energy_nn p q
  have h1 : 0 ≤ amplitude p q := by unfold amplitude;positivity
  obtain ⟨hs,ht⟩ := summable_int_iff_summable_nat_and_neg.mp (band_series p q).1
  have hl := telescope_bound (M := amplitude p q) hs h1 (fun n => by
    simpa only [Int.cast_natCast,Nat.abs_cast] using band_amplitude p hq n)
  have hr := telescope_bound (M := amplitude p q) ht h1 (fun n => by
    simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast] using
      band_amplitude p hq (-(n:ℤ)))
  rw [totalBands,Summable.tsum_of_nat_of_neg hs ht,two_mul]
  exact (sub_le_self _ (band_eq p q 0).1).trans (add_le_add hl hr)

def explicitCost (p : Parameters) (q : ℝ) :=
  3^4*(2*amplitude p q)^5 + tailCeiling p q +
  (budgetCeiling p q)^8 * (p.k^2*p.σ^2+(2+q)^2)

theorem ceiling_cost (p : Parameters) (hq : 0 ≤ q) :
    roughCost p q ≤ explicitCost p q ∧ smallCost p q ≤ explicitCost p q := by
  have hb := (cum_bounds p q 0).1.trans (cum_bounds p q 0).2
  have hr : roughCost p q ≤ 3^4*(2*amplitude p q)^5 + tailCeiling p q :=
    add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (algebraic_sum p hq) 5)
      (by norm_num)) (tail_ceiling p hq)
  have hs := pow_le_pow_left₀ (le_trans zero_le_two (gate_large p hq).le)
    (budget_ceiling p hq) 8
  have hp : 0 ≤ roughCost p q :=
    add_nonneg (by positivity) (integral_nonneg fun x => by unfold Pzero;positivity)
  exact ⟨hr.trans (le_add_of_nonneg_right (by positivity)),
    (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ p.k^2*p.σ^2+(2+q)^2)).trans
      (le_add_of_nonneg_left (hp.trans hr))⟩

end Wits.Gaussian.V14
