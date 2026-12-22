/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveTail

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

variable {m N i : ℕ}
def middle (m : ℕ) (w : ℝ) := (Icc (-(m:ℝ)) m).indicator (fun _ => (1+(m:ℝ)^2)*w)
theorem mid_int (m : ℕ) (w : ℝ) :
    Integrable (middle m w) ∧
    (∫ y, middle m w y) = 2*m*(1+(m:ℝ)^2)*w := by
  constructor
  · rw [middle,integrable_indicator_iff measurableSet_Icc]
    exact (integrableOn_const (ne_of_lt measure_Icc_lt_top))
  rw [middle,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m]),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem point_mass (h : prior μ B) (g : prior ν B)
    (hm : 0 < m) (hN : 4096*m^2 ≤ N) (hs : close μ ν m N) (y : ℝ) :
    size y * |density μ y-density ν y| ≤
    middle m (amp B*(1/4:ℝ)^N) y + (away m y*density μ y + away m y*density ν y) := by
  have ha := amp_pos B
  by_cases hx : |y| ≤ m
  · rw [middle,indicator_of_mem (mem_Icc.mpr (abs_le.mp hx)),away,if_neg (not_lt.mpr hx),
      zero_mul,zero_mul,add_zero,add_zero]
    have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hi
    exact mul_le_mul (add_le_add le_rfl hi) (mesh_estimate h g hm hN hs hx)
      (abs_nonneg _) (by positivity)
  rw [middle,indicator_of_notMem (mt (fun h => abs_le.mpr (mem_Icc.mp h)) hx),zero_add,
    away,if_pos (lt_of_not_ge hx),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold size;positivity)
  simpa only [abs_of_pos (density_pos μ y),abs_of_pos (density_pos ν y)]
    using abs_sub (density μ y) (density ν y)

theorem mid_decay (hN : 4096*m^2 ≤ N) (hi : i ≤ m^2) :
    2*m*(1+(m:ℝ)^2)*((1/4:ℝ)^N) ≤ 4*(1/2:ℝ)^i := by
  have hm : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hv : (m:ℝ)^2 ≤ ((2:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) hm 2
  have h1 : 2*m*(1+(m:ℝ)^2) ≤ 4*(2:ℝ)^N := by
    have he : (2:ℝ)^(m*3) ≤ 2^N := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]
    rw [pow_mul] at he
    have h2 : 1+(m:ℝ)^2 ≤ 2*((2:ℝ)^m)^2 := by
      linarith [one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)) (n := 2)]
    linarith [mul_le_mul hm h2 (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [mul_assoc,←mul_pow,show (2:ℝ)*(1/4) = 1/2 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : i ≤ N)) (by norm_num)

theorem mesh_gap (h : prior μ B) (g : prior ν B) (hm : 0 < m)
    (hN : 4096*m^2 ≤ N) (hi : i ≤ m^2) (hs : close μ ν m N) :
    distance μ ν ≤ 4*amp B*(1/2:ℝ)^i +
      ((∫ y, away m y*density μ y)+(∫ y, away m y*density ν y)) := by
  have h1 := (away_obs h (r := 0) (m := m) (by simp)).1
  have h2 := (away_obs g (r := 0) (m := m) (by simp)).1
  obtain ⟨hj,hf⟩ := mid_int m (amp B*(1/4:ℝ)^N)
  apply le_trans (integral_mono (mass_sum h g).1 (hj.add (h1.add h2))
    (point_mass h g hm hN hs))
  have hu : Integrable (fun y => away m y*density μ y+away m y*density ν y) := h1.add h2
  simp only [Pi.add_apply,integral_add hj hu,integral_add h1 h2,hf]
  linarith only [mul_le_mul_of_nonneg_left (mid_decay hN hi) (amp_pos B).le]

end Wits.Gaussian.Observe
