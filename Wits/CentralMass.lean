/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralDensity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
def lo (x : ℝ) := 0.3989/5.002 *
  (1-x^2/(2*4.998^2)+(x^2/(2*4.998^2))^2/2-(x^2/(2*4.998^2))^3/6)

theorem lo_cont : Continuous lo := by unfold lo; fun_prop

theorem lo_density {p : Parameters} (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    {x y : ℝ} (hx : y^2 ≤ x^2) : lo x ≤ dens p y :=
  (mul_le_mul_of_nonneg_left (cubic_floor (by positivity : 0 ≤ x^2/(2*4.998^2)))
    (by norm_num : (0:ℝ) ≤ 0.3989/5.002)).trans (density_floor hs hs' hx)

theorem paired_mass : 0.615 < 4*(∫ x in (2.7:ℝ)..5.4, lo x) := by
  let A : ℝ := 2*4.998^2
  let F := fun x : ℝ => 0.3989/5.002 * (x-x^3/(3*A)+x^5/(10*A^2)-x^7/(42*A^3))
  have hd (x : ℝ) : HasDerivAt F (lo x) x := by
    have h := hasDerivAt_id' x
    unfold F lo
    convert (((h.sub ((h.pow 3).div_const (3*A))).add
      ((h.pow 5).div_const (10*A^2))).sub ((h.pow 7).div_const (42*A^3))).const_mul
      (0.3989/5.002) using 1
    unfold A
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (lo_cont.intervalIntegrable _ _)]
  norm_num [F,A]

def four (f : ℝ → ℝ) (x : ℝ) := f (-x)+f (5.4-x)+(f (x-5.4)+f x)

theorem integral_four (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (2.7:ℝ)..5.4, four f x) = ∫ x in (-5.4:ℝ)..5.4, f x := by
  have h1 : Continuous (fun x : ℝ => f (-x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => f (5.4-x)) := by fun_prop
  have h3 : Continuous (fun x : ℝ => f (x-5.4)) := by fun_prop
  have h12 : Continuous (fun x : ℝ => f (-x)+f (5.4-x)) := h1.add h2
  have h34 : Continuous (fun x : ℝ => f (x-5.4)+f x) := h3.add hf
  unfold four
  rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _) (h34.intervalIntegrable _ _),
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_add (h3.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_right,sub_self,show (5.4:ℝ)-2.7 = 2.7 by norm_num,
    show (2.7:ℝ)-5.4 = -2.7 by norm_num,add_add_add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

end Wits.Gaussian.Central
