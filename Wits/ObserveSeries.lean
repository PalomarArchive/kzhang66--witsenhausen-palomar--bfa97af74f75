/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveInterpolate
public import Wits.CellMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

def approx (μ : Measure ℝ) (N : ℕ) (y : ℝ) :=
  density μ 0 * ∑ i ∈ Finset.range (N+1), realCoeff μ i*y^i
theorem approx_poly (μ : Measure ℝ) (N : ℕ) : Poly N (approx μ N) := by
  have he (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ N) :
      Poly N (fun y => ∑ i ∈ s, realCoeff μ i*y^i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Poly.C N 0
    | @insert i s hi ih =>
      have h1 := Poly.term (realCoeff μ i) i (hs i (by simp))
      have h2 := ih (fun j hj => hs j (by simp [hj]))
      simpa only [Finset.sum_insert hi] using h1.add h2
  exact (he _ (fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi))).mul _

theorem density_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) : density μ y ≤ 1 := by
  rw [density_eq]
  apply le_trans (mul_le_of_le_one_right norm_pos.le (show Z μ y ≤ 1 from ?_)) Quad.norm_one
  simpa using! integral_mono (Zint μ y) (integrable_const (1:ℝ)) (Wle y)
variable {N m : ℕ} {y : ℝ}
theorem approx_coef (h : prior μ B) (hm : 0 < m) (hy : |y| ≤ m) {n : ℕ}
    (hn : 4096*m^2 < n) :
    ‖realCoeff μ n*y^n‖ ≤ scale (B/2)*(1/32:ℝ)^n := by
  have h0 : 0 < n := by omega
  have h1 : 64*m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
  have h2 : 64*(m:ℝ) ≤ (Nat.sqrt n:ℝ) := by exact_mod_cast h1
  have hs := Nat.sqrt_pos.mpr h0
  have hd := scale_pos (B/2)
  have hw : weight n*(m:ℝ)^n ≤ (1/32:ℝ)^n := by
    rw [weight,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];linarith
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  have hz := coefficient_bound μ h.1 (by linarith [h.2] :
      Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*(B/2)) h0
  apply le_trans (mul_le_mul hz (pow_le_pow_left₀ (abs_nonneg _) hy n)
    (by positivity) (mul_nonneg hd.le (weight_pos h0).le))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hd.le

theorem approx_err (h : prior μ B) (hm : 0 < m) (hy : |y| ≤ m)
    (hN : 4096*m^2 ≤ N) :
    |density μ y - approx μ N y| ≤ scale (B/2)*(1/32:ℝ)^N := by
  have h1 := (hasSum_geometric_of_lt_one (r := (1/32:ℝ)) (by norm_num) (by norm_num)).mul_right
    (scale (B/2)*(1/32:ℝ)^(N+1))
  let f := fun i : ℕ => realCoeff μ i * y^i
  have he (i : ℕ) : ‖f (i+(N+1))‖ ≤ (1/32:ℝ)^i*(scale (B/2)*(1/32:ℝ)^(N+1)) := by
    apply le_trans (approx_coef h hm hy (show 4096*m^2 < i+(N+1) by omega))
    rw [pow_add];exact le_of_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he h1.summable
  have ht := (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum he h1.summable).trans_eq h1.tsum_eq)
  have hc := scale_pos (B/2)
  rw [Real.norm_eq_abs] at ht
  have hu : density μ y = density μ 0 * ((∑ i ∈ Finset.range (N+1), f i) +
      ∑' i, f (i+(N+1))) := by
    have hv : HasSum f (density μ y /density μ 0) := real_series μ y
    rw [hv.summable.sum_add_tsum_nat_add (N+1),hv.tsum_eq,mul_div_cancel₀ _ (density_pos _ _).ne']
  unfold approx
  rw [hu,mul_add,add_sub_cancel_left,abs_mul,abs_of_pos (density_pos μ 0)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (density_one μ 0))
  apply ht.trans
  rw [pow_succ];norm_num
  linarith [show 0 ≤ scale (B/2)*(1/32:ℝ)^N by positivity]

end Wits.Gaussian.Observe
