/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14LemmaD1

@[expose] public section
namespace Wits.Gaussian.V14
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def rationalCost (k σ q : ℚ) : ℚ :=
  let D := (2+q)*(1+1/k)
  let a := 2*(2+q)/k
  let u := 5+q+3*a+2*D+2
  let c := 2*(2*(1+512/k^2) + u^2/2 + 4*u)
  let b := 2*(4*c+4+2*D+6)
  let M := 6+12*(5+q)+4*(5+q)^2
  let C₂ := (2*k^2)⁻¹ * (M * (1+105))
  let E := k^2/64 * σ⁻¹ * C₂^2
  let H := 2*(3+D)^2+160*σ^2
  let U := (1+E)*H^2
  let T := k^2*(3+D)^2+(6+3*D+2+q)^2
  3^4*(2*U)^5 + T*(1+σ^18*34459425) + b^8*(k^2*σ^2+(2+q)^2)

theorem rational_cost_eq (p : Parameters) (k σ q : ℚ) (hk : p.k = k) (hs : p.σ = σ) :
    (rationalCost k σ q : ℝ) = explicitCost p q := by
  simp only [explicitCost,amplitude,energyCeiling,curvatureCeiling,majorCeiling,
    widthCeiling,tailCeiling,polyTail,budgetCeiling,jumpCeiling,jumpScale,rad,
    V13.Knots.cap,hk,hs,rationalCost,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_inv,
    Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]

end Wits.Gaussian.V14
