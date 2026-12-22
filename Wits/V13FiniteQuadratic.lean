/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideNormalize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem absorb (hq : 0 < q) (hk : 0 < k) (hv : (u-v)^2*q ≤ 2*a) (x : ℝ) :
    (x-v)^2 ≤ (1+4*k/q)*((x-u)^2+a/(2*k)) := by
  let s := 4*k/q
  have hs : 0 < s := by unfold s; positivity
  have hh : (u-v)^2 ≤ s*(a/(2*k)) := by
    rw [show s*(a/(2*k)) = 2*a/q by unfold s; field_simp; ring]
    exact (le_div_iff₀ hq).mpr hv
  apply le_of_mul_le_mul_left _ hs
  change s*(x-v)^2 ≤ s*((1+s)*((x-u)^2+a/(2*k)))
  linarith only [sq_nonneg (s*(x-u)-(u-v)),mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 1+s)]

theorem qpositive (ℓ : ℝ) (hp : 0 < ℓ) : 0 < TableBound.Q (ℓ/2) := by
  have he := mills_lower (ℓ/2)
  have hb : 0 < bell (ℓ/2) := by
    rw [bell_eq,Quad.shape]
    exact mul_pos norm_pos (Real.exp_pos _)
  exact pos_of_mul_pos_right ((mul_pos (by positivity) hb).trans_le he) (by positivity)
end Wits.Gaussian.V13.Fin
