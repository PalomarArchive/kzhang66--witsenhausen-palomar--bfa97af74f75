/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14BandWeights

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

theorem band_gaussian (p : Parameters) (q : ℝ) (j : ℤ) :
    bandWeight p q j ≤ weightBase p q * Real.exp (-2 * gaussianSlope p * (j:ℝ)^2) := by
  obtain ⟨h0,h1⟩ := base_eq p q
  by_contra! h
  have hp := pow_lt_pow_left₀ h (mul_nonneg h0 (Real.exp_pos _).le) (by decide : 5 ≠ 0)
  rw [mul_pow,h1,← Real.exp_nat_mul,(band_eq p q j).2] at hp
  push_cast at hp
  have hd := density_pos0 p
  have he := Real.exp_le_exp.mpr (exponent_bound p q j)
  have hh := mul_le_mul_of_nonneg_left (poly_exp (j:ℝ))
    (Real.exp_pos (-(away p q j)^2/(8*p.σ^2))).le
  rw [Real.exp_add,Real.exp_add] at he
  have hw : Real.exp (-(away p q j)^2/(8*p.σ^2)) * (2+|(j:ℝ)|)^4 ≤
      16*(Real.exp (offset p q)*Real.exp (-2 * gaussianSlope p * (j:ℝ)^2 * 5)) := by
    rw [mul_comm _ (5:ℝ)]
    linarith only [he,hh]
  unfold weight5 upper at hp
  exact not_le.mpr hp (by
    rw [mul_comm (5:ℝ)]
    linarith only [mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ p.k^2/64*dens p 0*(C2 p q)^2)])

def ratio (p : Parameters) := Real.exp (-gaussianSlope p)
def geom (p : Parameters) (j : ℤ) := ratio p ^ j.natAbs

theorem ratio_range (p : Parameters) : ratio p ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (slope_pos p))⟩

theorem geom_sum (p : Parameters) : Summable (geom p) ∧
    (∑' j : ℤ, geom p j) = 2*(1-ratio p)⁻¹-1 := by
  have hr := ratio_range p
  have hh := summable_geometric_of_lt_one hr.1.le hr.2
  have hs : Summable (geom p) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    simp only [geom,Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨hh,hh⟩
  obtain ⟨h1,h2⟩ := summable_int_iff_summable_nat_and_neg.mp hs
  refine ⟨hs,?_⟩
  rw [Summable.tsum_of_nat_of_neg h1 h2]
  simp only [geom,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_zero,pow_zero,
    tsum_geometric_of_lt_one hr.1.le hr.2,two_mul]

theorem geom_exp (p : Parameters) (j : ℤ) :
    geom p j = Real.exp (|(j:ℝ)| * (-gaussianSlope p)) := by
  unfold geom ratio
  rw [← Real.exp_nat_mul,Nat.cast_natAbs,Int.cast_abs]

theorem gaussian_geometric (p : Parameters) (q : ℝ) (j : ℤ) (hx : x^2 ≤ (j:ℝ)^2) :
    bandWeight p q j ≤ (weightBase p q * Real.exp (-gaussianSlope p * x^2))*geom p j := by
  have hj : |(j:ℝ)| ≤ (j:ℝ)^2 := by
    have hh : j.natAbs ≤ j.natAbs ^ 2 := by
      by_cases hz : j.natAbs = 0
      · simp [hz]
      simpa using pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr hz) (by decide : 1 ≤ 2)
    have hn : (j.natAbs:ℝ) ≤ (j.natAbs:ℝ)^2 := by exact_mod_cast hh
    rwa [Nat.cast_natAbs,Int.cast_abs,sq_abs] at hn
  refine (band_gaussian p q j).trans ?_
  rw [geom_exp, mul_assoc (weightBase p q),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (base_eq p q).1
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hx hj) (slope_pos p).le]

end Wits.Gaussian.V14
