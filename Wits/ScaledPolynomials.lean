/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ExpBounds

@[expose] public section
/- Divide both polynomials and the floor by the same positive scale.
   The nonconstant polynomial sums are then exactly rational. -/
namespace Wits.Gaussian.Quad
open Search Grid Cutoff Uniform
set_option maxHeartbeats 1500000

def qTerm (N : ℕ) (r : Bits) (j : ℕ) : ℚ :=
  (2/(Nat.sqrt (j+1):ℚ))^(j+1) * digit r false N j
def qP (N : ℕ) (r : Bits) (y : ℚ) :=
  ∑ j ∈ Finset.range N, qTerm N r j*y^(j+1)
def qD (N : ℕ) (r : Bits) (y : ℚ) :=
  ∑ j ∈ Finset.range N, qTerm N r j*(((j:ℚ)+1)*y^j)
def sExp (σ : ℚ) := 2*σ^2
def bExp (σ y : ℚ) := y^2+4*(σ+1)^2+sExp σ
noncomputable def denom (σ : ℚ) (N : ℕ) (r : Bits) (y : ℚ) :=
  max (Real.exp (-(sExp σ:ℝ))/4 + qP N r y) (Real.exp (-(bExp σ y:ℝ))/16)

theorem term_cast (σ : ℝ) (r : Bits) {j N : ℕ} (hj : j < N) :
    terms σ (kept N r) (j+1) = scale σ * qTerm N r j := by
  rw [qTerm,terms,Rat.cast_mul,digit_cast _ _ hj,← mul_assoc]
  unfold weight
  push_cast
  rfl

theorem poly_scale (σ : ℚ) (N : ℕ) (r : Bits) (y : ℚ) :
    poly σ N r y = scale σ * (Real.exp (-(sExp σ:ℝ))/4 + qP N r y) := by
  have h : scale σ * (Real.exp (-(sExp σ:ℝ))/4) = 1 := by
    unfold scale sExp
    push_cast
    rw [Real.exp_neg]
    field_simp
  rw [mul_add,h,qP,Rat.cast_sum,Finset.mul_sum,poly,Finset.sum_range_succ',terms,pow_zero,one_mul,add_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [term_cast _ _ (Finset.mem_range.mp hj),Rat.cast_mul,Rat.cast_pow,mul_assoc]

theorem dpoly_scale (σ : ℚ) (N : ℕ) (r : Bits) (y : ℚ) :
    dpoly σ N r y = scale σ * qD N r y := by
  rw [qD,Rat.cast_sum,Finset.mul_sum,dpoly,Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [term_cast _ _ (Finset.mem_range.mp hj),mul_assoc]
  push_cast
  rfl

theorem floor_scale (σ y : ℚ) :
    floorP σ y = scale σ * (Real.exp (-(bExp σ y:ℝ))/16) := by
  unfold scale floorP bExp
  simp only [sExp]
  push_cast
  rw [show -((y:ℝ)^2+4*((σ:ℝ)+1)^2+2*(σ:ℝ)^2) =
    (-(y:ℝ)^2-4*((σ:ℝ)+1)^2) + -(2*(σ:ℝ)^2) by ring,Real.exp_add,Real.exp_neg (2*(σ:ℝ)^2)]
  field_simp
  ring

theorem fraction_scaled (σ : ℚ) (N : ℕ) (r : Bits) (y : ℚ) :
    approx σ N r y = (y:ℝ)+clip (|(y:ℝ)|+2*((σ:ℝ)+1)) ((qD N r y:ℝ)/denom σ N r y) := by
  rw [approx,poly_scale,dpoly_scale,floor_scale,← mul_max_of_nonneg _ _ (scale_pos _).le,
    mul_div_mul_left _ _ (scale_pos _).ne']
  rfl
end Wits.Gaussian.Quad
