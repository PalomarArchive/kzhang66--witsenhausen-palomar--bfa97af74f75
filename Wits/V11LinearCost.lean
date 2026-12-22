/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11LinearReceiver

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem R_linear (c t : ℝ) :
    R (fun y => c*y) t = (1-c)^2*t^2 + c^2 := by
  let d := 2*c*(1-c)*t
  have he : (fun z => (t-c*(t+z))^2) =
      fun z => ((1-c)^2*t^2 - d*z) + c^2*z^2 := by
    funext z
    unfold d
    ring
  have h0 : Integrable (fun z : ℝ => (1-c)^2*t^2-d*z) noise :=
    (integrable_const _).sub (Remote.centered_noise.1.const_mul d)
  change (∫ z, (t-c*(t+z))^2 ∂noise) = _
  rw [he,integral_add h0 (unit_second.1.const_mul (c^2)),
    integral_sub (integrable_const _) (Remote.centered_noise.1.const_mul d),
    integral_const_mul,integral_const_mul,Remote.centered_noise.2]
  have h1 : (∫ z, z^2 ∂noise) = 1 := unit_second.2
  rw [integral_const_mul,h1]
  simp

theorem linear_formula (ha : 0 < a) (hs : p.σ = 5)
    (ht : Admissible p.source (fun x => a*x) (p.fit (fun x => a*x))) :
    p.cost (fun x => a*x) (p.fit (fun x => a*x)) =
      25*p.k^2*(a-1)^2+25*a^2/(1+25*a^2) := by
  let c := shrink (a^2*p.σ^2)
  let u := p.k^2*(a-1)^2+(1-c)^2*a^2
  have he : (fun x => row (p.k^2) (R (p.fit (fun x => a*x))) x (a*x)) =
      fun x => u*x^2+c^2 := by
    funext x
    rw [linear_posterior p ha,row,R_linear]
    unfold u c
    ring
  unfold cost
  rw [J_row ht,he,integral_add (p.source_moment.1.const_mul u) (integrable_const _),
    integral_const_mul,p.source_moment.2]
  simp [u,c,shrink,hs]
  have hp : 0 < 1+25*a^2 := by positivity
  have hp' : 0 < 1+a^2*5^2 := by positivity
  field_simp
  ring

theorem linear_floor (hk : 0 < K) (ha : 0 < a) :
    min (25*K/4) (25/29) ≤ 25*K*(a-1)^2+25*a^2/(1+25*a^2) := by
  rcases le_total a (1/2) with h|h
  · apply (min_le_left _ _).trans
    have h1 : (1:ℝ)/4 ≤ (a-1)^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    linarith [show 0 ≤ 25*a^2/(1+25*a^2) by positivity]
  apply (min_le_right _ _).trans
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

end Wits.Gaussian.V11
