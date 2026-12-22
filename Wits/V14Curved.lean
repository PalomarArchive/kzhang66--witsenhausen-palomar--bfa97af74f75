/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14LongCells
public import Wits.V13EndReflect
public import Wits.FifthRoot
public import Wits.FineExhaust

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh

def bend (T : ℝ → ℝ) (x : ℝ) := |deriv (deriv T) x|
def factor (p : Parameters) (T : ℝ → ℝ) (x : ℝ) :=
  p.k^2 * dens p x / deriv T x
def curved (T : ℝ → ℝ) : Set ℝ := {x | x ∈ clear T ∧ 0 < bend T x}

theorem bend_cont (h : x ∈ clear T) : ContinuousAt (bend T) x :=
  h.1.deriv.deriv.continuousAt.abs

theorem factor_cont (p : Parameters) (h : x ∈ clear T) : ContinuousAt (factor p T) x :=
  (continuousAt_const.mul (d_cont p).continuousAt).div h.1.deriv.continuousAt h.2.ne'

theorem factor_pos (p : Parameters) (h : x ∈ clear T) : 0 < factor p T x :=
  div_pos (mul_pos p.Kpos (d_pos p x)) h.2

theorem curved_open (T : ℝ → ℝ) : IsOpen (curved T) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  exact inter_mem ((clear_open T).mem_nhds hx.1) ((bend_cont hx.1).eventually (lt_mem_nhds hx.2))

theorem weight_cont (p : Parameters) (h : x ∈ clear T) : ContinuousAt (Mesh.weight p T) x :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1:ℝ)/5)).continuousAt.comp
    (((continuousAt_const.mul (d_cont p).continuousAt).mul
      (h.1.deriv.deriv.continuousAt.pow 2)).div h.1.deriv.continuousAt h.2.ne')

theorem weight_meas (p : Parameters) (T : ℝ → ℝ) : Measurable (Mesh.weight p T) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1:ℝ)/5)).measurable.comp
    (((measurable_const.mul (d_cont p).measurable).mul
      ((measurable_deriv (deriv T)).pow_const 2)).div (measurable_deriv T))

theorem weight_regular (p : Parameters) (h : x ∈ clear T) :
    0 ≤ Mesh.weight p T x ∧ Mesh.weight p T x ^ 5 = factor p T x * bend T x ^ 2 := by
  have h1 : 0 ≤ p.k^2*dens p x * (deriv (deriv T) x)^2 / deriv T x :=
    div_nonneg (mul_nonneg (mul_pos p.Kpos (d_pos p x)).le (sq_nonneg _)) h.2.le
  unfold Mesh.weight factor bend
  exact ⟨Real.rpow_nonneg h1 _,by rw [Spline.fifth_root_of_profile h1,sq_abs]; ring⟩

theorem curvature_zero (p : Parameters) (h : x ∈ clear T) (hz : x ∉ curved T) :
    Mesh.weight p T x = 0 := by
  have h0 : bend T x = 0 := le_antisymm (le_of_not_gt fun hu => hz ⟨h,hu⟩) (abs_nonneg _)
  have hh := (weight_regular p h).2
  rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  exact eq_zero_of_pow_eq_zero hh

end Wits.Gaussian.V14
