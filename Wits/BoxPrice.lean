/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxRisk

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
def A : ℤ := 1002001*P
def B : ℤ := 25000000
def multiplier : ℤ := B*P*(unit:ℤ)^2
def phiHigh (u : ℤ) : ℤ := hi false u.natAbs
def negPrice (v x : ℤ) := v*(if 0 ≤ v then phiLow x else phiHigh x)

theorem bell_hi (u : ℤ) : (P:ℝ)*bell (val u) ≤ (phiHigh u:ℝ) := by
  have h : bell (val u) = bell (point u.natAbs) := by
    rw [← val_mag]
    rcases le_total 0 (val u) with ha|ha
    · rw [abs_of_nonneg ha]
    rw [abs_of_nonpos ha,bell_neg]
  rw [h,bell_eq,phiHigh,Int.cast_natCast,P,Int.cast_natCast]
  exact (rounded false _).2

theorem neg_est (v x : ℤ) : (negPrice v x:ℝ) ≤ (v:ℝ)*((P:ℝ)*bell (val x)) := by
  unfold negPrice
  rw [Int.cast_mul]
  split
  · exact mul_le_mul_of_nonneg_left (bell_lo x) (by exact_mod_cast (by assumption : 0 ≤ v))
  exact mul_le_mul_of_nonpos_left (bell_hi x) (Int.cast_nonpos.mpr (le_of_not_ge (by assumption)))

def constant (r : ℤ → ℤ) (v : ℤ) := A*v^2+B*r v
def cross (s a b : ℤ) := 2*A*(b-a)*s
def sourceJump (s : ℤ) (r : ℤ → ℤ) (a c b : ℤ) :=
  probCharge (constant r b-constant r a) c - negPrice (cross s a b) c
def costInt (s : ℤ) (r : ℤ → ℤ) (a : ℤ) (t : Steps) :=
  P*(constant r a+A*s^2)+total (sourceJump s r) a t
def quad (s : ℝ) (r : ℤ → ℤ) (a : ℤ) (z : ℝ) := (A:ℝ)*((a:ℝ)-s*z)^2+(B:ℝ)*(r a:ℝ)

theorem source_step (s : ℤ) (r : ℤ → ℤ) (a c b : ℤ) :
    (P:ℝ)*(∫ z in Set.Ici (val c-0), quad s r b z-quad s r a z ∂noise) ≤
      (sourceJump s r a c b:ℝ) := by
  have h (z : ℝ) : quad s r b z-quad s r a z =
      ((constant r b-constant r a:ℤ):ℝ) - (cross s a b:ℝ)*z := by
    unfold quad constant cross
    push_cast
    ring
  simp_rw [h,sub_zero]
  rw [linear_tail,sourceJump,Int.cast_sub (probCharge _ _) (negPrice _ _)]
  linarith only [prob_est (constant r b-constant r a) c,neg_est (cross s a b) c]

theorem source_est (s : ℤ) (r : ℤ → ℤ) (a : ℤ) (t : Steps) (ho : ordered t) :
    (P:ℝ)*(∫ z, quad s r (pick a t z) z ∂noise) ≤ (costInt s r a t:ℝ) := by
  have hi (v) : Integrable (quad s r v) noise := (unit_quadratic _ _ _ _).1
  have he := (expect_table (quad s r) hi 0 a t ho).2
  simp only [zero_add] at he
  rw [he,costInt,Int.cast_add,mul_add,Int.cast_mul]
  apply add_le_add
  · apply le_of_eq
    congr 1
    unfold quad constant
    rw [(unit_quadratic _ _ _ _).2]
    push_cast;ring
  exact total_le (f := fun v c w => ∫ z in Set.Ici (val c-0), quad s r w z-quad s r v z ∂noise)
    (g := sourceJump s r) (source_step s r) a t

end Wits.Gaussian.TableBound
