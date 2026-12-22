/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14GaussianSeries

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

def totalBands (p : Parameters) (q : ℝ) := ∑' j : ℤ, bandWeight p q j
def tailBands (p : Parameters) (q x : ℝ) (j : ℤ) :=
  if x ≤ |(j:ℝ)| then bandWeight p q j else 0
def totalBound (p : Parameters) (q : ℝ) :=
  weightBase p q * (2*(1-ratio p)⁻¹-1)

theorem band_series (p : Parameters) (q : ℝ) :
    Summable (bandWeight p q) ∧ totalBands p q ≤ totalBound p q := by
  have hh (j : ℤ) : bandWeight p q j ≤ weightBase p q * geom p j := by
    simpa using gaussian_geometric (x := 0) p q j (by simp [sq_nonneg])
  have hs := (geom_sum p).1.mul_left (weightBase p q)
  have h := Summable.of_nonneg_of_le (fun j => (band_eq p q j).1) hh hs
  refine ⟨h,(h.tsum_le_tsum hh hs).trans_eq ?_⟩
  rw [tsum_mul_left,(geom_sum p).2]
  rfl

theorem tail_gaussian (p : Parameters) (q : ℝ) (hx : 0 ≤ x) :
    Summable (tailBands p q x) ∧
      (∑' j : ℤ, tailBands p q x j) ≤ totalBound p q * Real.exp (-gaussianSlope p*x^2) := by
  have hz (j) : 0 ≤ tailBands p q x j := by
    unfold tailBands
    split
    · exact (band_eq p q j).1
    · exact le_rfl
  have hh (j : ℤ) : tailBands p q x j ≤
      (weightBase p q * Real.exp (-gaussianSlope p*x^2)) * geom p j := by
    unfold tailBands
    split
    next h =>
      have hu := pow_le_pow_left₀ hx h 2
      rw [sq_abs] at hu
      exact gaussian_geometric p q j hu
    next =>
      have h1 := (base_eq p q).1
      exact mul_nonneg (mul_nonneg h1 (Real.exp_pos _).le)
        (pow_nonneg (ratio_range p).1.le _)
  have hs := (geom_sum p).1.mul_left (weightBase p q * Real.exp (-gaussianSlope p*x^2))
  have h := Summable.of_nonneg_of_le hz hh hs
  refine ⟨h,(h.tsum_le_tsum hh hs).trans_eq ?_⟩
  rw [tsum_mul_left,(geom_sum p).2,totalBound]
  ring

theorem C2_pos (p : Parameters) (hq : 0 ≤ q) : 0 < C2 p q := by
  have hh : (∫ _ : ℝ, (18:ℝ) ∂noise) ≤ ∫ z, major3 q z ∂noise := by
    apply integral_mono (integrable_const _) (major3_int q)
    intro z
    have h1 : 3 ≤ U3 q z := by unfold U3; linarith [abs_nonneg z]
    have h2 : 1 ≤ z^2+1 := le_add_of_nonneg_left (sq_nonneg _)
    have h3 : 0 ≤ (|z|^3+3*|z|)*U3 q z ^2 := by positivity
    change 18 ≤ major3 q z
    unfold major3
    linarith only [mul_le_mul h2 h1 (by norm_num) (by positivity),h3,abs_nonneg z]
  simp only [integral_const,probReal_univ,one_smul] at hh
  exact mul_pos (inv_pos.mpr (mul_pos zero_lt_two p.Kpos)) (lt_of_lt_of_le (by norm_num) hh)

theorem band_pos (p : Parameters) (hq : 0 ≤ q) (j : ℤ) : 0 < bandWeight p q j := by
  have h1 := C2_pos p hq
  have h2 := density_pos0 p
  have h3 := p.hk
  exact Real.rpow_pos_of_pos (by unfold weight5 upper; positivity) _

end Wits.Gaussian.V14
