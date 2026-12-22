/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalysisBase
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
/- Appendix F. The lower-grid mass calculations are external inputs. -/
open Finset
noncomputable section
namespace Wits.Cert
set_option maxHeartbeats 550000

theorem exp_constant : (10:ℝ)^26 < Real.exp (20*Real.pi) := by
  have h : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    _ < (2.7:ℝ)^62 := by norm_num
    _ ≤ Real.exp 1 ^ 62 := pow_le_pow_left₀ (by norm_num) h _
    _ = Real.exp ((62:ℕ)* (1:ℝ)) := (Real.exp_nat_mul _ _).symm
    _ < _ := Real.exp_lt_exp.mpr (by norm_num; linarith [Real.pi_gt_d2])

theorem trap {A : ℝ} (ha : 0 < A) :
    12*A^2/(Real.exp (20*Real.pi)-1) < A^2/(10:ℝ)^23 ∧
    4/(Real.exp (20*Real.pi)-1) < 1/(10:ℝ)^24 := by
  have hg := exp_constant
  have hp : 0 < Real.exp (20*Real.pi)-1 := by linarith
  constructor
  · rw [div_lt_div_iff₀ hp (by norm_num)]
    linarith [mul_lt_mul_of_pos_left hg (sq_pos_of_pos ha),sq_pos_of_pos ha]
  · rw [div_lt_div_iff₀ hp (by norm_num)]
    linarith

theorem normalizer : (0.3989:ℝ) < 1/Real.sqrt (2*Real.pi) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d6,Real.sq_sqrt (by positivity : 0 < 2*Real.pi).le]

theorem step_ratio (z t : ℝ) :
    Real.exp (-((z+t)^2)/2) = Real.exp (-(z^2)/2) * Real.exp (-(z*t)-t^2/2) := by
  rw [← Real.exp_add]; congr 1; ring

theorem ratio_next (z t : ℝ) :
    Real.exp (-((z+t)*t)-t^2/2) = Real.exp (-(z*t)-t^2/2) * Real.exp (-t^2) := by
  rw [← Real.exp_add]; congr 1; ring

variable {ι : Type}

def err (s : Finset ι) (p v : ι → ℝ) (a : ℝ) := ∑ i ∈ s, p i * (v i-a)^2

theorem optimum (s : Finset ι) (p v : ι → ℝ) (a : ℝ)
    (hp : 0 < ∑ i ∈ s, p i) :
    let m := ∑ i ∈ s, p i*v i
    let z := ∑ i ∈ s, p i
    err s p v a = (∑ i ∈ s, p i*v i^2) - m^2/z + z*(a-m/z)^2 := by
  dsimp
  have h : err s p v a = (∑ i ∈ s, p i*v i^2) - 2*a*(∑ i ∈ s, p i*v i) +
      (∑ i ∈ s, p i)*a^2 := by
    unfold err
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  field_simp
  ring

theorem missing_mass (s : Finset ι) (p P v : ι → ℝ) {a b A : ℝ}
    (hp : ∀ i ∈ s, p i ≤ P i) (hv : ∀ i ∈ s, |v i| ≤ A) (ha : |a| ≤ A)
    (hl : ∀ x, err s p v a ≤ err s p v x) (hh : ∀ x, err s P v b ≤ err s P v x) :
    err s p v a ≤ err s P v b ∧ err s P v b ≤ err s p v a + 4*A^2*(∑ i ∈ s, (P i-p i)) := by
  constructor
  · exact (hl b).trans (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hp i hi) (sq_nonneg _))
  · apply (hh a).trans
    unfold err
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h : |v i-a| ≤ 2*A := by linarith [abs_sub (v i) a,hv i hi]
    have hg := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hg
    linarith [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr (hp i hi))]

theorem rounding {s : Finset ι} (x y : ι → ℝ) {ε : ℝ} (h : ∀ i ∈ s, y i ≤ x i ∧ x i ≤ y i + ε) :
    (∑ i ∈ s, y i) ≤ ∑ i ∈ s, x i ∧
    (∑ i ∈ s, x i) ≤ (∑ i ∈ s, y i) + s.card*ε := by
  refine ⟨sum_le_sum fun i hi => (h i hi).1,?_⟩
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (fun i hi => (h i hi).2)

theorem table_consequence (J J400 J16000 : ℝ)
    (h0 : J ≤ J16000)
    (h1 : 0.16692289996435691 < J400) (h2 : J400 < 0.16692289996435692)
    (h3 : 0.16692231046570862 < J16000) (h4 : J16000 < 0.16692231046570863) :
    J < 0.166922310465709 ∧ J400 < 0.16692291 ∧
    0.00000058949864828 < J400-J16000 ∧ J400-J16000 < 0.00000058949864830 ∧
    J400-J16000 ≤ J400-J ∧ 0.000000589498 < J400-J := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
end Wits.Cert
