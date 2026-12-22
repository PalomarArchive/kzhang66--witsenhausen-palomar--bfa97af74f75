/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondPoint

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

theorem integrate_side (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..3, fourSide f x) = ∫ x in (0:ℝ)..12, f x := by
  have h1 : Continuous (fun x : ℝ => f (x+6)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => f (6-x)) := by fun_prop
  have h3 : Continuous (fun x : ℝ => f (12-x)) := by fun_prop
  unfold fourSide
  rw [intervalIntegral.integral_add ((hf.fun_add h1).intervalIntegrable _ _)
      ((h2.fun_add h3).intervalIntegrable _ _),
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (h1.intervalIntegrable _ _),
    intervalIntegral.integral_add (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_left,sub_zero,sub_zero,zero_add,
    show (6:ℝ)-3 = 3 by norm_num,show (12:ℝ)-3 = 3+6 by norm_num,add_add_add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

def both (f : ℝ → ℝ) (c s : ℝ) :=
  fourSide (fun x => f (c+x)) s+fourSide (fun x => f (c-x)) s

theorem both_cont {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) : Continuous (both f c) := by
  unfold both fourSide;fun_prop

theorem both_integral {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    (∫ x in (0:ℝ)..3, both f c x) = ∫ x in (c-12)..(c+12), f x := by
  have h1 : Continuous (fun x : ℝ => f (c+x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => f (c-x)) := by fun_prop
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Continuous (fourSide g) := by
    unfold fourSide;fun_prop
  unfold both
  rw [intervalIntegral.integral_add ((hi h1).intervalIntegrable _ _)
    ((hi h2).intervalIntegrable _ _),integrate_side _ h1,integrate_side _ h2,
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

theorem across_bins {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ)
    (h : ∀ i : ℕ, i < 150 → ∀ s ∈ Set.Ioo ((i:ℝ)/50) ((i+1:ℝ)/50), rate (one k i) ≤ f s)
    (n : ℕ) (hn : n ≤ 150) : rate (total k n)/50 ≤ ∫ s in (0:ℝ)..((n:ℝ)/50), f s := by
  induction n with
  | zero => simp [rate,total]
  | succ n ih =>
    have hh : (∫ _s in ((n:ℝ)/50)..((n+1:ℝ)/50), rate (one k n)) ≤
        ∫ s in ((n:ℝ)/50)..((n+1:ℝ)/50), f s :=
      intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
        intervalIntegrable_const (hf.intervalIntegrable _ _) (h n hn)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    rw [Nat.cast_succ,←intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 ((n:ℝ)/50)) (hf.intervalIntegrable _ _),total]
    have ha := ih (by omega)
    unfold rate at hh ha ⊢
    rw [Nat.cast_add]
    linarith only [hh,ha]

end Wits.Gaussian.Second
