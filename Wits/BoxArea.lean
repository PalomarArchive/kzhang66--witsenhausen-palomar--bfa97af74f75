/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxSeries

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
open Quad
def approx (d : Bool) (m : ℕ) (x : ℝ) :=
  (∑ n ∈ range m, element d (2*n) x) - ∑ n ∈ range m, element d (2*n+1) x

def unnorm (d : Bool) (x : ℝ) :=
  if d then (∫ z in (0:ℝ)..x, shape z) else shape x

theorem approx_step (d : Bool) (m : ℕ) (x : ℝ) :
    approx d (m+1) x = approx d m x + element d (2*m) x-element d (2*m+1) x := by
  rw [approx,approx,sum_range_succ,sum_range_succ];ring

theorem even_eq (m : ℕ) (x : ℝ) : tay (2*m) (x^2/2) = approx false m x := by
  induction m with
  | zero => simp [tay,approx]
  | succ m ih =>
    rw [approx_step,← ih,show 2*(m+1)=2*m+1+1 by omega,tay,sum_range_succ,sum_range_succ,tay,
      show (-(x^2/2))^(2*m+1) = -((x^2/2)^(2*m+1)) from Odd.neg_pow (by exact ⟨m,rfl⟩) _,
      show (-(x^2/2))^(2*m) = (x^2/2)^(2*m) from Even.neg_pow (even_two_mul _) _]
    simp only [element,if_false,Bool.false_eq_true,baseTerm]
    ring

theorem odd_eq (m : ℕ) (x : ℝ) :
    tay (2*m+1) (x^2/2) = approx false m x + element false (2*m) x := by
  rw [← even_eq,tay,sum_range_succ,tay,
    show (-(x^2/2))^(2*m) = (x^2/2)^(2*m) from Even.neg_pow (even_two_mul _) _]
  rfl

theorem approx_cont (m : ℕ) : Continuous (approx false m) := by
  unfold approx element baseTerm; simp only [Bool.false_eq_true,if_false];fun_prop

theorem approx_d (m : ℕ) (x : ℝ) : HasDerivAt (approx true m) (approx false m x) x := by
  apply HasDerivAt.fun_sub
  · exact HasDerivAt.fun_sum (A := fun i => element true (2*i)) (fun i _ => primitive_term (2*i) x)
  exact HasDerivAt.fun_sum (A := fun i => element true (2*i+1)) (fun i _ => primitive_term (2*i+1) x)

theorem approx_bounds (d : Bool) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    approx d m x ≤ unnorm d x ∧ unnorm d x ≤ approx d m x + element d (2*m) x := by
  have h (y : ℝ) : approx false m y ≤ shape y ∧ shape y ≤ approx false m y + element false (2*m) y := by
    rw [← odd_eq,← even_eq]
    exact alternating m _ (by positivity)
  cases d
  · exact h x
  let f := fun y => approx false m y + element false (2*m) y
  have hc : Continuous f := (approx_cont m).add
    (show Continuous (element false (2*m)) by change Continuous (baseTerm _);unfold baseTerm;fun_prop)
  have hs : Continuous shape := by unfold shape;fun_prop
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hx ((approx_cont m).intervalIntegrable _ _)
    (hs.intervalIntegrable _ _) (fun y _ => (h y).1)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hx (hs.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun y _ => (h y).2)
  have h0 : approx true m 0 = 0 := by simp [approx,element]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => approx_d m y)
    ((approx_cont m).intervalIntegrable _ _),h0,sub_zero] at h1
  have hf (y) : HasDerivAt (fun t => approx true m t + element true (2*m) t) (f y) y :=
    (approx_d m y).add (primitive_term _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
    (hc.intervalIntegrable _ _),h0,show element true (2*m) 0 = 0 by simp [element],add_zero,sub_zero] at h2
  exact ⟨h1,h2⟩

end Wits.Gaussian.TableBound
