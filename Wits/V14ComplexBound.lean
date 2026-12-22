/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14DiskMajorant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}

theorem derivative_disk_le (p : Parameters) (hc : Continuous g) (hq : 0 ≤ q)
    (hg : ∀ y, |g y| ≤ 2*|y|+q) (hz : ‖z‖ ≤ r) :
    ‖diskDerivative p g z‖ ≤ diskMax p q r := by
  unfold diskDerivative diskMax
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_mul (2:ℂ),Complex.norm_two,norm_pow,
    Complex.norm_of_nonneg p.hk.le]
  apply add_le_add le_rfl
  apply le_trans (div_le_div_of_nonneg_right (jet2_bound hc hq hg hz)
    (by positivity : 0 ≤ 2*p.k^2))
  exact le_of_eq (by ring)

theorem equation_D3 (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q) :
    Differentiable ℂ (diskDerivative p (p.fit A)) ∧
    (∀ x : ℝ, diskDerivative p (p.fit A) (x:ℂ) = ((deriv (coord p A) x:ℝ):ℂ)) ∧
    (∀ r : ℝ, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖diskDerivative p (p.fit A) z‖ ≤
        1+16/p.k^2 * Real.exp (r^2/2) * (∫ t, (1+q+r+|t|)^4 ∂noise)) := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit A) := post_cont _
  have hq := (Real.sqrt_nonneg _).trans hm
  have hg := (input_bounds h hm).2.2.1
  refine ⟨disk_entire p hc hq hg,?_,fun r z hz => derivative_disk_le p hc hq hg hz⟩
  intro x
  have he : deriv (coord p A) x = 1+deriv (deriv (R (p.fit A))) x/(2*p.k^2) :=
    ((hasDerivAt_id' x).add ((smooth h x).deriv.differentiableAt.hasDerivAt.div_const _)).deriv
  rw [diskDerivative,jet2_formula hc hq hg,he]
  push_cast
  rfl

end Wits.Gaussian.V14
