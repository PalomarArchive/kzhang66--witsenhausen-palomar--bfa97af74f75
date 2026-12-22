/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SplineJet

@[expose] public section
/- v8, lines 6218–6224. An alternative cell comparison. The lower
   estimate holds for every affine competitor. The upper estimate allows
   any perturbation of the explicitly matched endpoint values. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace Wits.Gaussian.Spline
set_option maxHeartbeats 1400000
variable {ℓ c θ a b : ℝ}

theorem matched_square {x y : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1) (he : |y| ≤ θ*ℓ^2) :
    (1-θ)*x^2 - θ*ℓ^4 ≤ (x+y)^2 ∧ (x+y)^2 ≤ (1+θ)*x^2 + 2*θ*ℓ^4 := by
  have h1 : 2*|x| * |y| ≤ θ*(x^2+ℓ^4) := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*|x|)).trans
    nlinarith only [mul_nonneg ht (sq_nonneg (|x|-ℓ^2)),congrArg (fun z => θ*z) (sq_abs x)]
  rw [mul_assoc,← abs_mul] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,← pow_mul,show 2*2=(4:ℕ) by decide] at h2
  constructor <;> linarith [sq_nonneg y, neg_le_abs (x*y), le_abs_self (x*y),
    mul_le_mul_of_nonneg_right (show θ^2 ≤ θ by nlinarith) (show 0 ≤ ℓ^4 by positivity)]

def error (ℓ : ℝ) (w u : ℝ → ℝ) := ∫ z in (-ℓ/2)..(ℓ/2), w z * u z^2

theorem weighted_cell_lower {w u : ℝ → ℝ} (hl : 0 < ℓ) (ha : 0 ≤ a)
    (ht : 0 ≤ θ) (hu : θ ≤ 1) (A B : ℝ)
    (hw : ∀ z ∈ Icc (-ℓ/2) (ℓ/2), a ≤ w z)
    (hi : IntervalIntegrable (fun z => w z * u z^2) volume (-ℓ/2) (ℓ/2))
    (he : ∀ z ∈ Icc (-ℓ/2) (ℓ/2), |u z - (res ℓ c z + (A+B*z))| ≤ θ*ℓ^2) :
    a*((1-θ)*c^2/720-θ)*ℓ^5 ≤ error ℓ w u := by
  let v := fun z => res ℓ c z + (A+B*z)
  have hv : IntervalIntegrable (fun z => (1-θ)*v z^2) volume (-ℓ/2) (ℓ/2) := by
    apply Continuous.intervalIntegrable;unfold v res;fun_prop
  have hb : (∫ z in (-ℓ/2)..(ℓ/2), a*((1-θ)*v z^2-θ*ℓ^4)) ≤ error ℓ w u := by
    apply intervalIntegral.integral_mono_on (by linarith) _ hi
    · intro z hz
      apply (mul_le_mul_of_nonneg_right (hw z hz) (sq_nonneg (u z))).trans'
      apply mul_le_mul_of_nonneg_left _ ha
      simpa only [v,add_sub_cancel] using (matched_square (x := v z) ht hu (he z hz)).1
    · apply Continuous.intervalIntegrable;unfold v res;fun_prop
  apply le_trans _ hb
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hv intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  unfold v
  rw [exact_quadratic]
  have h : 0 ≤ a*(1-θ)*(ℓ*A^2+ℓ^3*B^2/12) :=
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hu)) (by positivity)
  linarith

theorem weighted_cell_upper {w u : ℝ → ℝ} (hl : 0 < ℓ) (hb : 0 ≤ b)
    (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (hw : ∀ z ∈ Icc (-ℓ/2) (ℓ/2), w z ≤ b)
    (hi : IntervalIntegrable (fun z => w z * u z^2) volume (-ℓ/2) (ℓ/2))
    (he : ∀ z ∈ Icc (-ℓ/2) (ℓ/2), |u z - res ℓ c z| ≤ θ*ℓ^2) :
    error ℓ w u ≤ b*((1+θ)*c^2/720+2*θ)*ℓ^5 := by
  have hv : IntervalIntegrable (fun z => (1+θ)*(res ℓ c z)^2) volume (-ℓ/2) (ℓ/2) := by
    apply Continuous.intervalIntegrable;unfold res;fun_prop
  have hh : error ℓ w u ≤ ∫ z in (-ℓ/2)..(ℓ/2), b*((1+θ)*(res ℓ c z)^2+2*θ*ℓ^4) := by
    apply intervalIntegral.integral_mono_on (by linarith) hi
    · apply Continuous.intervalIntegrable;unfold res;fun_prop
    · intro z hz
      apply (mul_le_mul_of_nonneg_right (hw z hz) (sq_nonneg (u z))).trans
      apply mul_le_mul_of_nonneg_left _ hb
      simpa only [add_sub_cancel] using (matched_square (x := res ℓ c z) ht hu (he z hz)).2
  apply hh.trans_eq
  have heq : (∫ z in (-ℓ/2)..(ℓ/2), res ℓ c z ^ 2) = c^2*ℓ^5/720 := by
    simpa using exact_quadratic ℓ c 0 0
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hv intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,heq]
  ring
end Wits.Gaussian.Spline
