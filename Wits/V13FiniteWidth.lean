/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteScaling
public import Wits.V13FiniteLog

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
def tau (a : ℝ) := log (a^2)/a^2
def width (a : ℝ) := 4*√(a^2+log (a^2))

theorem tau_info (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    0 < tau a ∧ tau a ≤ 3/16 ∧ 4 ≤ a := by
  exact ⟨div_pos (by linarith [log_floor ha2]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (log_roof ha2),by nlinarith⟩

theorem width_floor (ha : 0 < a) (ha2 : 16 ≤ a^2) : 4*a ≤ width a := by
  have hh := log_floor ha2
  have ht := Real.sq_sqrt (show 0 ≤ a^2+log (a^2) by linarith)
  unfold width
  nlinarith [Real.sqrt_nonneg (a^2+log (a^2))]

theorem width_shape (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    (width a/(4*a))^2 = 1+tau a := by
  have hh := log_floor ha2
  rw [div_pow,width,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ a^2+log (a^2)),tau]
  have h0 : a^2 ≠ 0 := by positivity
  rw [mul_pow,mul_div_mul_left _ _ (by norm_num : (4:ℝ)^2 ≠ 0),add_div,div_self h0]

theorem cubic (hs : 1 ≤ a) (ht : t ≤ 3/16) (he : a^2 = 1+t) :
    a^3 ≤ 1+1.6*t := by
  have hs' : a ≤ 1+t/2 := by nlinarith [sq_nonneg (a-1)]
  have ht' : 0 ≤ t := by nlinarith
  calc
    _ = (1+t)*a := by rw [← he];ring
    _ ≤ (1+t)*(1+t/2) := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ ≤ _ := by nlinarith

theorem width_cost (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    M p (width a) ≤ (1+1.6*tau a)*M p (4*a) := by
  have hh : 0 < 4*a := by positivity
  have ht : 1 ≤ width a/(4*a) := (one_le_div hh).mpr (width_floor ha ha2)
  have he := scale_bound p hh ht
  rw [div_mul_cancel₀ _ hh.ne'] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right (cubic ht (tau_info ha ha2).2.1 (width_shape ha ha2))
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem width_roof (ha2 : 16 ≤ a^2) (ha : 0 < a) :
    width a/2 ≤ 35/16*a := by
  have hh := log_floor ha2
  have ht := Real.sq_sqrt (show 0 ≤ a^2+log (a^2) by linarith)
  unfold width
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [ht,log_roof ha2,sq_nonneg a]
end Wits.Gaussian.V13.Fin
