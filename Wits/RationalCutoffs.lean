/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalTail

@[expose] public section
/- A computable majorant for the first three cutoff tests. Each
   varying prefactor is polynomial in m. -/
open MeasureTheory Set
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 1850000

def hBudget (k σ : ℚ) (m : ℕ) :=
  let c := 3*(m:ℚ)+2*(σ+1)+2
  (1+2*k^2*m + ((4*4+4*c)+((4+c^2)*2+2*c)))*m

def rConstant (σ : ℚ) := 2*(4*3^⌈sExp σ⌉₊:ℚ)*(4*3^⌈4*(σ+1)^2⌉₊:ℚ)
def rBudget (σ : ℚ) (m : ℕ) :=
  let N : ℕ := 100*m^2
  20*((m:ℚ)+(σ+1)+1)*(1+(m:ℚ)+2*(σ+1))*rConstant σ*
    ((N:ℚ)^2+2*(N+2))
def limitQ (k σ : ℚ) (m : ℕ) :=
  let d := decayQ σ m
  max (rBudget σ m*d) (max (hBudget k σ m*d) (max (2*d) (max (srcQ k σ*d) (noiseQ σ*d))))

theorem abs_moments : (∫ z, |z|^3 ∂noise) ≤ 4 ∧ (∫ z, |z|^2 ∂noise) = 1 ∧
    (∫ z, |z|^1 ∂noise) ≤ 2 := by
  have hi (i : ℕ) : Integrable (fun z : ℝ => |z|^i) noise := by
    simpa only [abs_pow] using (Transfer.noise_int i).abs
  have h2 : (∫ z, |z|^2 ∂noise) = 1 := by simpa only [sq_abs, noise] using unit_second.2
  have h4 : (∫ z, |z|^4 ∂noise) = 3 := by
    simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] using Transfer.noise_four
  have h (n : ℕ) : (∫ z, |z|^n ∂noise) ≤ (∫ z, |z|^(n+1) ∂noise) + 1 := by
    have he : ∀ z : ℝ, |z|^n ≤ |z|^(n+1)+1 := by
      intro z
      rcases le_total |z| 1 with t|t
      · exact (pow_le_one₀ (abs_nonneg _) t).trans (le_add_of_nonneg_left (by positivity))
      exact (pow_le_pow_right₀ t (Nat.le_succ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hu := integral_mono (hi n) ((hi (n+1)).add (integrable_const _)) he
    simp only [Pi.add_apply,integral_add (hi _) (integrable_const _)] at hu
    simpa using hu
  exact ⟨by linarith [h 3],h2,by linarith [h 1]⟩

theorem exp_grid (σ : ℚ) (m : ℕ) :
    (1/2:ℝ)^(gridN m) ≤ decayQ σ m := by
  rw [decayQ_cast]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((exp_small _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem hBudget_ok (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) (m : ℕ) :
    p.modulus m*m*(1/2:ℝ)^(gridN m) ≤ (hBudget k σ m:ℝ)*decayQ σ m := by
  apply (mul_le_mul_of_nonneg_left (exp_grid σ m)
    (mul_nonneg (zero_le_one.trans (p.modulus_one m)) (Nat.cast_nonneg _))).trans
  apply mul_le_mul_of_nonneg_right _ (by rw [decayQ_cast];positivity)
  rw [modulus,H_polynomial]
  unfold hBudget
  push_cast
  rw [hk,hs]
  obtain ⟨h3,h2,h1⟩ := abs_moments
  rw [h2,mul_one]
  gcongr

theorem omitted_ok (σ : ℚ) (m : ℕ) :
    (1/2:ℝ)^(gridN m)+(2:ℝ)^(-(m:ℝ)^2/64) ≤ 2*decayQ σ m := by
  rw [two_mul]
  apply add_le_add (exp_grid σ m)
  rw [decayQ_cast,one_div_pow,one_div,← Real.rpow_natCast (2:ℝ) (exponentQ σ m),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [exp_le σ m,Nat.cast_nonneg (α := ℝ) (exponentQ σ m),
    show 0 ≤ (exponentQ σ m:ℝ)*(σ:ℝ)^2 by positivity]
end Wits.Gaussian.Quad
