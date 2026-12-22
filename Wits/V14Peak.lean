/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Tent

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

def rowEnergy (p : Parameters) (A : ℝ → ℝ) (x : ℝ) :=
  p.k^2 * x^2 + R (p.fit A) x

theorem row_energy_deriv (h : Response p A B) (x : ℝ) :
    HasDerivAt (rowEnergy p A) (2*p.k^2 * coord p A x) x := by
  unfold rowEnergy coord
  have hp := p.hk
  convert (((hasDerivAt_id' x).pow 2).const_mul (p.k^2)).add
    (smooth h x).differentiableAt.hasDerivAt using 1
  field_simp
  ring

theorem peak_formula (h : Response p A B) (a : ℝ) :
    tent a (fun v => 2*p.k^2 * deriv (coord p A) v) =
      rowEnergy p A a + rowEnergy p A (-a) - 2*rowEnergy p A 0 := by
  have hc : Continuous (deriv (coord p A)) := continuous_iff_continuousAt.mpr fun v =>
    (analytic h v).deriv.continuousAt
  exact tent_identity (G := fun v => 2*p.k^2 * coord p A v) a (row_energy_deriv h)
    (fun v => ((analytic h v).differentiableAt.hasDerivAt.const_mul _))
    (continuous_const.mul hc)

def rad (p : Parameters) (q : ℝ) := 2*(2+q)/p.k

theorem peak (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q) :
    ∃ v ∈ Icc (-rad p q) (rad p q), 1/2 ≤ deriv (coord p A) v := by
  have hq := (Real.sqrt_nonneg _).trans hm
  have hp := p.hk
  let a := rad p q
  have ha : 0 ≤ a := by unfold a rad; positivity
  have h1 : rowEnergy p A 0 ≤ (2+q)^2 := by
    simpa [rowEnergy] using V13.Inverse.risk hq (input_bounds h hm).2.2.1 0
  have h2 (v) : p.k^2 * v^2 ≤ rowEnergy p A v := le_add_of_nonneg_right (R_nn _ _)
  have h3 : p.k^2 * a^2 = 4*(2+q)^2 := by
    unfold a rad
    field_simp
    ring
  have h4 : 0 < (2+q)^2 := by positivity
  by_contra hno
  have hn (v) (hv : v ∈ Icc (-a) a) : deriv (coord p A) v < 1/2 :=
    lt_of_not_ge fun h => hno ⟨v,hv,h⟩
  have hc : Continuous (deriv (coord p A)) := continuous_iff_continuousAt.mpr fun v =>
    (analytic h v).deriv.continuousAt
  have ht := tent_le (b := p.k^2) ha (continuous_const.fun_mul hc :
    Continuous (fun v => 2*p.k^2 * deriv (coord p A) v)) (by
      intro v hv
      try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
      linarith only [mul_lt_mul_of_pos_left (hn v hv) p.Kpos])
  rw [peak_formula h] at ht
  have hm' := h2 (-a)
  rw [neg_sq] at hm'
  linarith only [ht,h1,h2 a,hm',h3,h4]

end Wits.Gaussian.V14
