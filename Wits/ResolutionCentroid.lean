/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionMoment

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {N i j : ℕ} {x y : ℝ}
def avg (N i : ℕ) := (∫ x in cell N i, x ∂noise)/(1/N:ℝ)
theorem mean_eq (hi : i < N) : (∫ x in cell N i, x ∂noise) = 1/N*avg N i := by
  have hn : 0 < N := Nat.zero_lt_of_lt hi
  rw [avg,mul_div_cancel₀ _ (by positivity)]
theorem avg_le (hi : i < N) (h : ∀ x ∈ cell N i, x ≤ y) : avg N i ≤ y := by
  have hn : 0 < N := Nat.zero_lt_of_lt hi
  have he := setIntegral_mono_on (f := fun x : ℝ => x) (g := fun _ => y)
    Remote.centered_noise.1.integrableOn (integrable_const _) (cell_meas N i) h
  rw [mean_eq hi,setIntegral_const,smul_eq_mul,cell_mass hi] at he
  exact le_of_mul_le_mul_left he (by positivity)
theorem le_avg (hi : i < N) (h : ∀ x ∈ cell N i, y ≤ x) : y ≤ avg N i := by
  have hn : 0 < N := Nat.zero_lt_of_lt hi
  have he := setIntegral_mono_on (f := fun _ : ℝ => y) (g := fun x : ℝ => x)
    (integrable_const _) Remote.centered_noise.1.integrableOn (cell_meas N i) h
  rw [mean_eq hi,setIntegral_const,smul_eq_mul,cell_mass hi] at he
  exact le_of_mul_le_mul_left he (by positivity)
theorem avg_order (hi : i ≤ j) (hj : j < N) : avg N i ≤ avg N j := by
  rcases hi.eq_or_lt with rfl|h
  · exact le_rfl
  exact avg_le (h.trans hj) fun _ hx => le_avg hj fun _ hy => (earlier hx hy h).le

theorem within_cell (hi : i < N) :
    (∫ x in cell N i, centered (avg N i) x ∂noise) ≤ 0 := by
  have hn : 0 < N := Nat.zero_lt_of_lt hi
  let c := avg N i
  have h1 : 0 ≤ ∫ x in before N i, centered c x ∂noise := by
    rcases before_shape hn hi.le with ⟨_,he⟩|⟨_,he⟩|⟨z,he,_⟩
    · simp [he]
    · rw [he,setIntegral_univ,centered_total]
    have hz : z ≤ c := le_avg hi fun x hx => le_of_not_gt fun h => hx.2 (by rw [he];exact h)
    rw [he,centered_left]
    exact mul_nonneg (sub_nonneg.mpr hz) (bell_pos _).le
  have h2 : (∫ x in before N (i+1), centered c x ∂noise) ≤ 0 := by
    rcases before_shape hn (show i+1 ≤ N from hi) with ⟨_,he⟩|⟨_,he⟩|⟨z,he,_⟩
    · simp [he]
    · rw [he,setIntegral_univ,centered_total]
    have hz : c ≤ z := avg_le hi fun x hx => le_of_lt (show x ∈ Iio z by rw [← he];exact hx.1)
    rw [he,centered_left]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (bell_pos _).le
  have he := setIntegral_union (split_before N i).1 (cell_meas N i)
    (centered_int c).integrableOn (centered_int c).integrableOn
  rw [(split_before N i).2] at he
  change (∫ x in cell N i, centered c x ∂noise) ≤ 0
  linarith only [he,h1,h2]

theorem mean_cancel (hi : i < N) :
    (∫ x in cell N i, x-avg N i ∂noise) = 0 := by
  rw [integral_sub Remote.centered_noise.1.integrableOn (integrable_const _),mean_eq hi,
    setIntegral_const,smul_eq_mul,cell_mass hi,sub_self]

theorem variance_cell (hi : i < N) :
    Integrable (fun x => (x-avg N i)^2) noise ∧
    (∫ x in cell N i, (x-avg N i)^2 ∂noise) ≤ 1/N := by
  let c := avg N i
  have he : (fun x => (x-avg N i)^2) = fun x => centered c x - c*(x-c) + 1 := by
    ext x;unfold centered c;ring
  have h1 : Integrable (fun x => x-c) noise := Remote.centered_noise.1.sub (integrable_const c)
  have h2 : Integrable (fun x => centered c x-c*(x-c)) noise :=
    (centered_int c).sub (h1.const_mul _)
  rw [he]
  refine ⟨h2.add (integrable_const _),?_⟩
  rw [integral_add h2.integrableOn (integrable_const _),integral_sub (centered_int c).integrableOn
    (h1.const_mul _).integrableOn,integral_const_mul,show (∫ x in cell N i, x-c ∂noise) = 0
      from mean_cancel hi,setIntegral_const,smul_eq_mul,cell_mass hi,mul_one,mul_zero,sub_zero]
  exact add_le_of_nonpos_left (within_cell hi)

end Wits.Gaussian.Resolution
