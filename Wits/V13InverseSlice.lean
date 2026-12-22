/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSecant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

theorem slice_identity (h : Response p A B) (v x l : ℝ) :
    (state p B v-x)*((if B x ≤ v then (1:ℝ) else 0)-(if x ≤ l then 1 else 0)) =
      (Ioc (min (state p B v) l) (max (state p B v) l)).indicator
        (fun z => |z-state p B v|) x := by
  have he (hx : B x ≤ v) : x ≤ state p B v :=
    (h.state_at x).symm.le.trans (h.state_mono hx)
  have hh (hx : ¬B x ≤ v) : state p B v ≤ x :=
    (h.state_mono (le_of_not_ge hx)).trans_eq (h.state_at x)
  rcases lt_trichotomy x (state p B v) with ht|ht|ht
  · have hf : B x ≤ v := by by_contra hlt; exact not_le.mpr ht (hh hlt)
    simp only [indicator,mem_Ioc,min_lt_iff,le_max_iff,if_pos hf,
      not_lt.mpr ht.le,ht.le,false_or,true_or,and_true,abs_of_neg (sub_neg.mpr ht)]
    by_cases hl : x ≤ l
    · simp [hl,not_lt_of_ge hl]
    simp [hl,lt_of_not_ge hl]
  · simp [ht,indicator]
  have hf : ¬ B x ≤ v := fun hlt => not_le.mpr ht (he hlt)
  simp only [indicator,mem_Ioc,min_lt_iff,le_max_iff,if_neg hf,
    ht,not_le.mpr ht,true_or,false_or,true_and,abs_of_pos (sub_pos.mpr ht)]
  split_ifs <;> ring

def target (p : Parameters) (A : ℝ → ℝ) (a b : ℝ) :=
  secant (coord p A a) (coord p A b) a b
def approx (p : Parameters) (A : ℝ → ℝ) (a b : ℝ) :=
  secant a b (coord p A a) (coord p A b)
def band (x y : ℝ) := Ioc (min x y) (max x y)
theorem vertical (h : Response p A B) (hab : a < b) (hF : coord p A a < coord p A b)
    (hv : v ∈ closure (range B)) (f : ℝ → ℝ) :
    (fun x => f x*flux p B (target p A a b) (x,v)) =
    (band (coord p A v) (approx p A a b v)).indicator
      (fun x => f x*|x-coord p A v|) := by
  funext x
  rw [(on_piece h hv).1]
  unfold flux diffInd target approx band
  simp only [cross hab hF,slice_identity h]
  exact (indicator_mul_right _ _ _).symm
end Inverse

end Wits.Gaussian.V13
