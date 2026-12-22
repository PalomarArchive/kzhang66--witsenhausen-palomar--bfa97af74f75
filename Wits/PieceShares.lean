/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FifthRoot

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters
set_option maxHeartbeats 3000000
namespace Allocation
variable {ι : Type} [Fintype ι] {A s : ι → ℝ} {a b r : ℝ}

def score (A s : ι → ℝ) := (∑ i, A i^5/s i^4)/720

theorem tangent_eq (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 < r)
    (he : 5*r^4*a-4*r^5*b = a^5/b^4) : a = r*b := by
  rw [eq_div_iff (by positivity)] at he
  have hq : 0 < a^3+2*a^2*(r*b)+3*a*(r*b)^2+4*(r*b)^3 := by positivity
  have hz : (a-r*b)^2*(a^3+2*a^2*(r*b)+3*a*(r*b)^2+4*(r*b)^3) = 0 := by
    linarith only [he]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hq.ne'))

theorem share_lower (ha : ∀ i, 0 ≤ A i) (hs : ∀ i, 0 < s i) (hs' : ∑ i, s i = 1) :
    (∑ i, A i)^5/720 ≤ score A s := by
  let r := ∑ i, A i
  have hr : 0 ≤ r := Finset.sum_nonneg (fun i _ => ha i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fifth_young (ha i) (hs i) hr)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hs'] at hh
  unfold score
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact le_trans (le_of_eq (by unfold r; ring)) hh

theorem share_eq (ha : ∀ i, 0 ≤ A i) (hr : 0 < ∑ i, A i)
    (hs : ∀ i, 0 < s i) (hs' : ∑ i, s i = 1) :
    score A s = (∑ i, A i)^5 / 720 ↔ ∀ i, s i = A i / ∑ j, A j := by
  let r := ∑ i, A i
  have he : (∑ i, (5*r^4*A i-4*r^5*s i)) = r^5 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hs']
    unfold r
    ring
  constructor
  · intro h i
    have hf : (∑ i, (5*r^4*A i-4*r^5*s i)) = ∑ i, A i^5/s i^4 := by
      rw [he]
      unfold score at h
      linarith only [h]
    have hh := (Finset.sum_eq_sum_iff_of_le (fun i _ => fifth_young (ha i) (hs i) hr.le)).mp hf
    exact (eq_div_iff hr.ne').mpr ((mul_comm _ _).trans
      (tangent_eq (ha i) (hs i) hr (hh i (Finset.mem_univ i))).symm)
  intro ht
  have hh : (∑ i, A i^5/s i^4) = ∑ i, (5*r^4*A i-4*r^5*s i) := by
    apply Finset.sum_congr rfl
    intro i _
    have h : A i = r*s i := ((eq_div_iff hr.ne').mp (ht i)).symm.trans (mul_comm _ _)
    rw [h]
    have := hs i
    field_simp
    ring
  rw [score,hh,he]
end Allocation
end Wits.Gaussian.Spline
