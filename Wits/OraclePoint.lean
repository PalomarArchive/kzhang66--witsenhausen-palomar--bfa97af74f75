/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleRaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

open Uniform
variable {p : Parameters} {a : Plant} {σ : ℝ}

def normal (s : Raw) := prod (lit 2) (prod s s)
def period (s : Raw) (y : ℚ) :=
  plus (plus (lit (y^2)) (prod (lit 4) (prod (plus s (lit 1)) (plus s (lit 1))))) (normal s)
def denominator (a : Plant) (N : ℕ) (r : Bits) (y : ℚ) :=
  larger (plus (prod (decay (normal a.s)) (lit (1/4))) (lit (qP N r y)))
    (prod (decay (period a.s y)) (lit (1/16)))
noncomputable def Dn (σ : ℝ) (N : ℕ) (r : Bits) (y : ℚ) :=
  max (Real.exp (-(2*σ^2))/4 + qP N r y)
    (Real.exp (-((y:ℝ)^2+4*(σ+1)^2+2*σ^2))/16)

theorem den_ok (h : Valid a.s σ) (N : ℕ) (r : Bits) (y : ℚ) :
    Valid (denominator a N r y) (Dn σ N r y) := by
  have u := two.mul h.square
  have v := ((const_ok (y^2)).add (four.mul (h.add unity).square)).add u
  rw [Rat.cast_pow] at v
  have hl := ((u.small (by positivity)).mul (const_ok (1/4))).add (const_ok (qP N r y))
  have hr := (v.small (by positivity)).mul (const_ok (1/16))
  unfold Dn denominator period normal
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one_div] using hl.high hr

theorem den_safe (a : Plant) (N : ℕ) (r : Bits) (y : ℚ) : safe (denominator a N r y) := by
  obtain ⟨x,hx,_⟩ := a.hs
  exact (den_ok hx N r y).safe_of (lt_max_of_lt_right (by positivity))

def point (a : Plant) (N : ℕ) (r : Bits) (y : ℚ) : Raw :=
  let b := plus (mag (lit y)) (prod (lit 2) (plus a.s (lit 1)))
  plus (lit y) (larger (neg b) (smaller b
    (div (lit (qD N r y)) (denominator a N r y) (den_safe a N r y))))

theorem fraction (σ : ℝ) (N : ℕ) (r : Bits) (y : ℚ) :
    approx σ N r y = (y:ℝ) + clip (|(y:ℝ)|+2*(σ+1)) ((qD N r y:ℝ)/Dn σ N r y) := by
  have hp : poly σ N r y = scale σ * (Real.exp (-(2*σ^2))/4 + qP N r y) := by
    have h : scale σ * (Real.exp (-(2*σ^2))/4) = 1 := by
      unfold scale;rw [Real.exp_neg];field_simp
    rw [mul_add,h,qP,Rat.cast_sum,Finset.mul_sum,poly,Finset.sum_range_succ',terms,pow_zero,one_mul,add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [term_cast _ _ (Finset.mem_range.mp hj),Rat.cast_mul,Rat.cast_pow,mul_assoc]
  have hd : dpoly σ N r y = scale σ * qD N r y := by
    rw [qD,Rat.cast_sum,Finset.mul_sum,dpoly,Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [term_cast _ _ (Finset.mem_range.mp hj),mul_assoc]
    push_cast;rfl
  have hf : floorP σ y = scale σ * (Real.exp (-((y:ℝ)^2+4*(σ+1)^2+2*σ^2))/16) := by
    unfold scale floorP
    rw [show -((y:ℝ)^2+4*(σ+1)^2+2*σ^2) =
      (-(y:ℝ)^2-4*(σ+1)^2) + -(2*σ^2) by ring,Real.exp_add,Real.exp_neg (2*σ^2)]
    field_simp;ring
  rw [approx,hp,hd,hf,←mul_max_of_nonneg _ _ (scale_pos _).le,
    mul_div_mul_left _ _ (scale_pos _).ne']
  rfl

theorem point_ok (h : Matches a p) (N : ℕ) (r : Bits) (y : ℚ) :
    Valid (point a N r y) (approx p.σ N r y) := by
  have hb := (const_ok y).absolute.add (two.mul (h.s.add unity))
  rw [fraction]
  exact (const_ok y).add (hb.negated.high (hb.low
    ((const_ok (qD N r y)).quotient (den_ok h.s N r y) (den_safe _ _ _ _))))

end Wits.Gaussian.Oracle
