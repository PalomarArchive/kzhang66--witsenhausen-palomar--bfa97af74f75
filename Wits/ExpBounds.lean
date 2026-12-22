/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ExecutableScore

@[expose] public section
/- Rational enclosures of a negative exponential, including a strictly
   positive rational lower bound needed in the clipped quotient. -/
namespace Wits.Gaussian.Quad
set_option maxHeartbeats 1250000

def expSteps (u δ : ℚ) : ℕ := ⌈u^2/δ⌉₊ + 1
def expQ (u δ : ℚ) : ℚ :=
  let n := expSteps u δ
  ((1+u/n)⁻¹)^n
def lowerExp (u : ℚ) : ℚ := 1/3^⌈u⌉₊

theorem lowerExp_pos (u : ℚ) : 0 < lowerExp u := by unfold lowerExp;positivity

theorem exponential_upper {x : ℝ} {n : ℕ} (h : x ≤ (n:ℝ)) :
    Real.exp x ≤ (3:ℝ)^n := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  apply (Real.exp_le_exp.mpr h).trans
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he n

theorem lowerExp_bound (u : ℚ) : (lowerExp u:ℝ) ≤ Real.exp (-(u:ℝ)) := by
  rw [Real.exp_neg,← one_div,lowerExp]
  push_cast
  exact one_div_le_one_div_of_le (Real.exp_pos _) (exponential_upper (by exact_mod_cast Nat.le_ceil u))

theorem expQ_error {u δ : ℚ} (hu : 0 ≤ u) (hd : 0 < δ) :
    Real.exp (-(u:ℝ)) ≤ (expQ u δ:ℝ) ∧
    (expQ u δ:ℝ)-Real.exp (-(u:ℝ)) ≤ δ := by
  let n := expSteps u δ
  have hn : 0 < n := Nat.succ_pos _
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  let y := (u:ℝ)/n
  have hy : 0 ≤ y := by unfold y;positivity
  have h1 := one_step hy
  have h2 : (1+y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 := power_cost (Real.exp_pos _).le h2 h1.1 n
  have h4 : (expQ u δ:ℝ) = ((1+y)⁻¹)^n := by unfold expQ;push_cast;rfl
  have h5 : Real.exp (-(u:ℝ)) = Real.exp (-y)^n := by
    rw [← Real.exp_nat_mul,mul_neg,show (n:ℝ)*y = u by unfold y;field_simp]
  rw [h4,h5]
  refine ⟨pow_le_pow_left₀ (Real.exp_pos _).le h1.1 n,
    h3.trans ((mul_le_mul_of_nonneg_left h1.2 hpos.le).trans ?_)⟩
  have h6 : u^2/δ ≤ (n:ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h7 : (u:ℝ)^2 ≤ (n:ℝ)*δ := by exact_mod_cast (div_le_iff₀ hd).mp h6
  rw [show (n:ℝ)*y^2 = (u:ℝ)^2/n by unfold y;field_simp,div_le_iff₀ hpos,mul_comm]
  exact h7
end Wits.Gaussian.Quad
