/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SeriesCut

@[expose] public section
/- Appendix C. The polynomial, its analytic derivative, and the
   approximate receiver at the exact prefix of an arbitrary extension. -/
open Filter Set Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search Uniform
set_option maxHeartbeats 950000

def poly (σ : ℝ) (N : ℕ) (r : Bits) (y : ℝ) :=
  ∑ j ∈ Finset.range (N+1), terms σ (kept N r) j*y^j
def dpoly (σ : ℝ) (N : ℕ) (r : Bits) (y : ℝ) :=
  ∑ j ∈ Finset.range (N+1), terms σ (kept N r) j*((j:ℝ)*y^(j-1))
def ddpoly (σ : ℝ) (N : ℕ) (r : Bits) (y : ℝ) :=
  ∑ j ∈ Finset.range (N+1), terms σ (kept N r) j*((j:ℝ)*(((j-1:ℕ):ℝ)*y^(j-1-1)))
def floorP (σ y : ℝ) := (1/4)*Real.exp (-y^2-4*(σ+1)^2)
def approx (σ : ℝ) (N : ℕ) (r : Bits) (y : ℝ) :=
  y + clip (|y|+2*(σ+1)) (dpoly σ N r y / max (poly σ N r y) (floorP σ y))
def radius (σ : ℝ) (m N : ℕ) := (1+(m:ℝ)+2*(σ+1))*E σ m N/floorP σ m

theorem floor_pos (σ y : ℝ) : 0 < floorP σ y := by unfold floorP; positivity
theorem floor_le {m y : ℝ} (σ : ℝ) (hy : |y| ≤ m) : floorP σ m ≤ floorP σ y := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hh
  unfold floorP
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem derivative_pair (σ : ℝ) (N : ℕ) (r : Bits) (y : ℝ) :
    HasDerivAt (poly σ N r) (dpoly σ N r y) y ∧
    HasDerivAt (dpoly σ N r) (ddpoly σ N r y) y := by
  constructor
  · apply HasDerivAt.fun_sum (A := fun j z => terms σ (kept N r) j*z^j)
    intro j _
    simpa only [mul_one] using! (((hasDerivAt_id' y).pow j).const_mul (terms σ (kept N r) j))
  apply HasDerivAt.fun_sum (A := fun j z => terms σ (kept N r) j*((j:ℝ)*z^(j-1)))
  intro j _
  simpa only [mul_one] using! ((((hasDerivAt_id' y).pow (j-1)).const_mul
    (j:ℝ)).const_mul (terms σ (kept N r) j))

theorem polynomial_error {m N : ℕ} (hm : 0 < m) (hN : 100*m^2 ≤ N)
    (σ : ℝ) (r : Bits) {y : ℝ} (hy : |y| ≤ m) :
    |poly σ N r y - P σ (profile r) y| ≤ E σ m N ∧
    |dpoly σ N r y - deriv (P σ (profile r)) y| ≤ E σ m N := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs := seriesBound_sum σ h1
  rw [P_sum,P_deriv_series]
  constructor
  · apply series_error hm hN σ r (fun n => y^n)
    · intro n hn
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hy n).trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))
    exact Summable.of_norm_bounded hs fun n => (both_bounds σ (profile r) _ h1 hy).1
  apply series_error hm hN σ r (fun n => (n:ℝ)*y^(n-1))
  · intro n _
    rw [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hy _).trans
      (pow_le_pow_right₀ h1 (by omega))) (by positivity)
  exact Summable.of_norm_bounded hs fun n => (both_bounds σ (profile r) _ h1 hy).2

theorem uniform_receiver {m N : ℕ} (hm : 0 < m) (hN : 100*m^2 ≤ N)
    {σ : ℝ} (hs : 0 < σ) (r : Bits) {y : ℝ} (hy : |y| ≤ m) :
    |approx σ N r y - trial σ (profile r) y| ≤ radius σ m N := by
  obtain ⟨h1,h2⟩ := polynomial_error hm hN σ r hy
  have hu := floor_le σ hy
  have ha : 0 ≤ |y|+2*(σ+1) := by positivity
  have h3 := (abs_max_sub_max_le_abs _ _ (floorP σ y)).trans h1
  have he := (abs_nonneg _).trans h1
  rw [approx,trial,add_sub_add_left_eq_sub]
  apply (truncation_error ha (floor_pos σ m) (hu.trans (le_max_right _ _))
    (hu.trans (le_max_right _ _)) h3 h2).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he) (floor_pos _ _).le

theorem fixed_prefix {N : ℕ} {r s : Bits} (h : rank r (2*N^2) = rank s (2*N^2))
    (σ : ℝ) : approx σ N r = approx σ N s := by
  have he : kept N r = kept N s := congrArg profile (trunc_eq h)
  funext y
  simp only [approx,dpoly,poly,he]
end Wits.Gaussian.Cutoff
