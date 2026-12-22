/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11ComplexRisk

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

abbrev BiPoly := Polynomial (Polynomial ℝ)

def readPoly (P : Polynomial ℝ) (z : ℂ) :=
  ∑ i ∈ Finset.range (P.natDegree+1), (P.coeff i:ℂ) * z^i
def massCoeff (P : Polynomial ℝ) :=
  ∑ i ∈ Finset.range (P.natDegree+1), ‖(P.coeff i:ℂ)‖
def evaluate (P : BiPoly) (x y : ℝ) :=
  ∑ i ∈ Finset.range (P.natDegree+1), (P.coeff i).eval y * x^i
def substitute (P : BiPoly) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ i ∈ Finset.range (P.natDegree+1), readPoly (P.coeff i) z * (f z)^i

theorem substitute_entire (P : BiPoly) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (substitute P f) := by
  unfold substitute
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.mul _ (hf.pow i)
  unfold readPoly
  apply Differentiable.fun_sum
  intro j _
  fun_prop

theorem read_real (P : Polynomial ℝ) (x : ℝ) :
    readPoly P (x:ℂ) = ((P.eval x:ℝ):ℂ) := by
  rw [Polynomial.eval_eq_sum_range]
  simp [readPoly]

theorem substitute_real (P : BiPoly) {f : ℂ → ℂ} (hf : f (y:ℂ) = (x:ℂ)) :
    substitute P f y = (evaluate P x y:ℂ) := by
  simp only [substitute,evaluate,read_real,hf,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem mass_nn (P : Polynomial ℝ) : 0 ≤ massCoeff P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem read_upper (P : Polynomial ℝ) {z : ℂ} {n : ℕ}
    (hn : P.natDegree ≤ n) (hz : 1 ≤ ‖z‖) :
    ‖readPoly P z‖ ≤ massCoeff P * ‖z‖^n := by
  unfold massCoeff readPoly
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn)) (norm_nonneg _)

theorem top_norm {d : ℕ} (A : ℕ → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖z‖ * ‖∑ i ∈ Finset.range d, A i*z^i‖ ≤
      (∑ i ∈ Finset.range d, ‖A i‖) * ‖z‖^d := by
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg z))
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Finset.mem_range.mp hi)) (norm_nonneg _)

theorem read_lower (P : Polynomial ℝ) (hp : P ≠ 0) :
    ∃ b > 0, ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → b ≤ ‖readPoly P z‖ := by
  let A := fun i => (P.coeff i:ℂ)
  let d := P.natDegree
  let M := ∑ i ∈ Finset.range d, ‖A i‖
  have hn : 0 < ‖A d‖ := by
    unfold A d
    rw [Polynomial.coeff_natDegree,norm_pos_iff,Ne,Complex.ofReal_eq_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  let b := ‖A d‖/2
  have hb : 0 < b := half_pos hn
  refine ⟨b,hb,max 1 (M/b),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz
  obtain ⟨h1,h2⟩ := max_le_iff.mp hz
  let S := ∑ i ∈ Finset.range d, A i * z^i
  have h3 : ‖S‖ ≤ b * ‖z‖^d := by
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one h1)
    rw [← mul_assoc]
    exact (top_norm A h1).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp h2) (by positivity))
  have he : readPoly P z = S + A d*z^d := Finset.sum_range_succ _ _
  have h4 : ‖A d*z^d‖ ≤ ‖readPoly P z‖ + ‖S‖ := by
    simpa only [he,add_sub_cancel_left] using norm_sub_le (readPoly P z) S
  rw [norm_mul,norm_pow] at h4
  have h5 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := d) h1) hb.le
  unfold b at *
  linarith

end Wits.Gaussian.V11
