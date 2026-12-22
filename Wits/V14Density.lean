/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Fifth
public import Wits.PieceProfile

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline
variable {a b : ℝ} {A ρ : ℝ → ℝ}

def fifth (A : ℝ → ℝ) (x : ℝ) := A x ^ (1/5:ℝ)

theorem profile_ineq (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ t ∈ Icc a b, 0 ≤ A t) (hr : ContinuousOn ρ (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < ρ t) (hi : (∫ t in Icc a b, ρ t) = 1) :
    (∫ t in Icc a b, fifth A t)^5 ≤ (∫ t in Icc a b, A t / ρ t^4) ∧
    ((∫ t in Icc a b, A t / ρ t^4) = (∫ t in Icc a b, fifth A t)^5 ↔
      ∀ t ∈ Icc a b, fifth A t = (∫ u in Icc a b, fifth A u)*ρ t) := by
  have hq : ContinuousOn (fifth A) (Icc a b) :=
    hA.rpow_const (fun _ _ => Or.inr (by norm_num))
  have hn : ∀ t ∈ Icc a b, 0 ≤ fifth A t := fun t ht => Real.rpow_nonneg (ha t ht) _
  have heq : (∫ t in Icc a b, A t / ρ t^4) =
      (∫ t in Icc a b, fifth A t ^5 / ρ t^4) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change A t / ρ t ^ 4 = (A t ^ (1/5:ℝ)) ^ 5 / ρ t ^ 4
    rw [fifth_root_of_profile (ha t ht)]
  rw [heq]
  refine ⟨?_,fifth_equality hab hq hn hr hp hi⟩
  have h := coefficient_lower isCompact_Icc hq hn hr hp hi
  unfold Spline.coeff at h
  linarith

variable {p : Parameters}
def branchA (H : Branch p a b) (x : ℝ) := H.w x * H.q x ^ 2

theorem equation_5_8 (H : Branch p a b) :
    (∀ x, fifth (branchA H) x = (p.k^2*Central.dens p x*H.q x^2 / H.d x)^(1/5:ℝ)) ∧
    (∫ t in Icc a b, fifth (branchA H) t)^5 ≤ (∫ t in Icc a b, branchA H t / H.ρ t^4) ∧
    ((∫ t in Icc a b, branchA H t / H.ρ t^4) = (∫ t in Icc a b, fifth (branchA H) t)^5 ↔
      ∀ t ∈ Icc a b, fifth (branchA H) t = (∫ u in Icc a b, fifth (branchA H) u)*H.ρ t) := by
  refine ⟨?_,profile_ineq H.ab (H.wc.mul (H.qc.pow 2))
    (fun _ ht => mul_nonneg (H.wp ht).le (sq_nonneg _)) H.dens_cont H.dens_pos H.prob⟩
  intro t
  unfold fifth branchA Branch.w
  rw [div_mul_eq_mul_div]

theorem optimal_density (H : Branch p a b)
    (hm : 0 < ∫ t in Icc a b, fifth (branchA H) t) :
    ((∫ t in Icc a b, branchA H t / H.ρ t^4) = (∫ t in Icc a b, fifth (branchA H) t)^5 ↔
      ∀ t ∈ Icc a b, H.ρ t = fifth (branchA H) t / (∫ u in Icc a b, fifth (branchA H) u)) := by
  rw [(equation_5_8 H).2.2]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  rw [eq_div_iff hm.ne',mul_comm (H.ρ t),eq_comm]

theorem affine_profile (H : Branch p a b) (hz : ∀ t ∈ Icc a b, H.q t = 0) :
    (∫ t in Icc a b, branchA H t / H.ρ t^4) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)
  simp [branchA,hz t ht]

end Wits.Gaussian.V14
