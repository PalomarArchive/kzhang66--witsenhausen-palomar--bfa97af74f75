/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignCell
public import Wits.V13DesignFifth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

def lineMean (u v : ℝ) := (u^2+u*v+v^2)/3
theorem line_identity (u v : ℝ) (hab : a < b) :
    (∫ x in a..b, (u+v*x)^2)/(b-a) = lineMean (u+v*a) (u+v*b) := by
  let P := fun x : ℝ => u^2*x+u*v*x^2+v^2/3*x^3
  have hp (x) : HasDerivAt P ((u+v*x)^2) x := by
    let h := hasDerivAt_id' x
    convert (((h.const_mul (u^2)).add ((h.pow 2).const_mul (u*v))).add
      ((h.pow 3).const_mul (v^2/3))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun z _ => hp z)
    (by apply Continuous.intervalIntegrable;fun_prop),div_eq_iff (sub_pos.mpr hab).ne']
  unfold P lineMean;ring
theorem line_optimal (u v : ℝ) :
    lineMean u (-u/2) = u^2/4 ∧ lineMean u v - lineMean u (-u/2) = (v+u/2)^2/3 ∧
    (lineMean u v ≤ lineMean u (-u/2) ↔ v = -u/2) := by
  have he : lineMean u v - lineMean u (-u/2) = (v+u/2)^2/3 := by unfold lineMean;ring
  refine ⟨by unfold lineMean;ring,he,?_⟩
  rw [←sub_nonpos,he]
  constructor
  · intro h
    have hn : (v+u/2)^2 = 0 := by linarith [sq_nonneg (v+u/2)]
    linarith [sq_eq_zero_iff.mp hn]
  intro h;rw [h];linarith

theorem four_mean (u v : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    (u+v*x)^2 ≤ 4*((∫ y in a..b, (u+v*y)^2)/(b-a)) := by
  rw [line_identity u v hab]
  have h1 : (u+v*a)^2 ≤ 4*lineMean (u+v*a) (u+v*b) := by
    unfold lineMean;linarith only [sq_nonneg ((u+v*b)+(u+v*a)/2)]
  have h2 : (u+v*b)^2 ≤ 4*lineMean (u+v*a) (u+v*b) := by
    unfold lineMean;linarith only [sq_nonneg ((u+v*a)+(u+v*b)/2)]
  have hp := mul_nonneg (sq_nonneg v) (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [mul_nonneg (sub_nonneg.mpr hab.le) hp,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx.1)]
end Design

end Wits.Gaussian.V13
