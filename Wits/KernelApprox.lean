/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridIntervals

@[expose] public section
/- An alternative exact rational quadrature. An upper approximation to
   exp(-u) uses (1+u/n)^(-n). No floating point transcendental functions
   are called by the executable definitions. -/
open Set Filter Topology
namespace Wits.Gaussian.Quad
set_option maxHeartbeats 1200000
def kernel (n : ℕ) (x : ℚ) : ℚ := ((1+x^2/2/n)⁻¹)^n
noncomputable def shape (x : ℝ) := Real.exp (-(x^2/2))

theorem one_step {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (1+u)⁻¹ ∧ (1+u)⁻¹-Real.exp (-u) ≤ u^2 := by
  constructor
  · rw [Real.exp_neg]
    rw [← one_div, ← one_div (1+u)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp u])
  have h : (1+u)⁻¹ ≤ u^2 + (1-u) := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ u^3 by positivity]
  linarith [Real.add_one_le_exp (-u)]

theorem power_cost {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (n : ℕ) :
    b^n-a^n ≤ n*(b-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have h := pow_le_one₀ ha (hab.trans hb) (n := n)
    have h1 := mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_pow_left₀ ha hab n)) hb
    have h2 := mul_le_of_le_one_left (sub_nonneg.mpr hab) h
    linarith

theorem approximation {n : ℕ} (hn : 0 < n) (x : ℚ) :
    |(kernel n x:ℝ)-shape x| ≤ (x:ℝ)^4/n := by
  let y := (x:ℝ)^2/2
  let u := y/n
  have hy : 0 ≤ y := by unfold y;positivity
  have hu : 0 ≤ u := by unfold u;positivity
  have h1 := one_step hu
  have h2 : (1+u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hp := power_cost (Real.exp_pos _).le h2 h1.1 n
  have h3 := hp.trans (mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg n))
  have h4 : (kernel n x:ℝ) = ((1+u)⁻¹)^n := by unfold u y kernel;push_cast;rfl
  have h5 : shape x = Real.exp (-u)^n := by
    rw [← Real.exp_nat_mul,shape]
    unfold u y
    congr 1
    field_simp
  rw [h4,h5,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos _).le h1.1 n))]
  refine h3.trans ?_
  unfold u y
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn
  rw [show (n:ℝ)*((x:ℝ)^2/2/n)^2 = (x:ℝ)^4/4/n by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (x:ℝ)^4 by positivity]) hn1.le

theorem exp_diff {a b : ℝ} (ha : a ≤ 0) (hab : b ≤ a) :
    Real.exp a-Real.exp b ≤ a-b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,add_sub_cancel] at h
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr ha)]

theorem shape_lip {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |shape x-shape y| ≤ |x-y| *R := by
  have h : |-(x^2/2)- -(y^2/2)| ≤ |x-y| *R := by
    rw [show -(x^2/2)- -(y^2/2) = (x-y)*(-(x+y)/2) by ring,abs_mul,abs_div,abs_neg,
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le x y]) (abs_nonneg _)
  unfold shape
  rcases le_total (-(y^2/2)) (-(x^2/2)) with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hh))]
    exact (exp_diff (by linarith [sq_nonneg x]) hh).trans ((le_abs_self _).trans h)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hh))]
  rw [abs_sub_comm] at h
  exact (exp_diff (by linarith [sq_nonneg y]) hh).trans ((le_abs_self _).trans h)
end Wits.Gaussian.Quad
