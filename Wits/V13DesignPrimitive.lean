/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Fourth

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

def poly (ℓ z : ℝ) := z^2-ℓ^2/12
def J (ℓ z : ℝ) := z*(z^2-ℓ^2/4)/3
def I2 (ℓ z : ℝ) := (z^2-ℓ^2/4)^2/12
theorem first (ℓ z : ℝ) : HasDerivAt (I2 ℓ) (J ℓ z) z := by
  convert (((((hasDerivAt_id' z).pow 2).sub_const (ℓ^2/4)).pow 2).div_const 12) using 1
  · rfl
  unfold J;norm_num;ring
theorem second (ℓ z : ℝ) : HasDerivAt (J ℓ) (poly ℓ z) z := by
  convert ((hasDerivAt_id' z).mul (((hasDerivAt_id' z).pow 2).sub_const (ℓ^2/4))).div_const 3 using 1
  · rfl
  unfold poly;norm_num;ring
theorem edges (ℓ : ℝ) :
    J ℓ (-ℓ/2)=0 ∧ J ℓ (ℓ/2)=0 ∧ I2 ℓ (-ℓ/2)=0 ∧ I2 ℓ (ℓ/2)=0 := by
  unfold I2 J
  refine ⟨?_,?_,?_,?_⟩ <;> ring
theorem mass (ℓ : ℝ) :
    (∫ z in (-ℓ/2)..(ℓ/2), I2 ℓ z) = ℓ^5/360 := by
  let P := fun z : ℝ => (z^5/5-ℓ^2/6*z^3+ℓ^4/16*z)/12
  have hd (z) : HasDerivAt P (I2 ℓ z) z := by
    let h := hasDerivAt_id' z
    convert ((((h.pow 5).div_const 5).sub ((h.pow 3).const_mul (ℓ^2/6))).add
      (h.const_mul (ℓ^4/16))).div_const 12 using 1
    unfold I2;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun z _ => hd z)
    (by apply Continuous.intervalIntegrable;unfold I2;fun_prop)]
  unfold P;ring
theorem norm (ℓ : ℝ) :
    (∫ z in (-ℓ/2)..(ℓ/2), (poly ℓ z)^2) = ℓ^5/180 := by
  have he := exact_quadratic ℓ 2 0 0
  simp only [res,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul,zero_mul,zero_add,add_zero] at he
  unfold poly
  rw [he]
  ring
theorem orthogonal (ℓ u v : ℝ) :
    (∫ z in (-ℓ/2)..(ℓ/2), poly ℓ z*(u+v*z)) = 0 := by
  simpa only [res,poly,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul] using cell_orthogonal ℓ 2 u v
end Design

end Wits.Gaussian.V13
