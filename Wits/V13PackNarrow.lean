/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackCenter

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem narrow_original (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) (hs : p.σ ≤ 1) :
    (1-tau a)*p.σ^2 ≤ p.σ^2*(1-2*(2*a*bell (2*a)+TableBound.Q (2*a))) ∧
    p.σ^2*(1-2*(2*a*bell (2*a)+TableBound.Q (2*a))) ≤ M p (4*a) := by
  constructor
  · rw [mul_comm _ (p.σ^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have ht := small_tail (show 0 ≤ 2*a by positivity)
    rw [show (2*a)^2/4 = a^2 by ring,Real.exp_neg] at ht
    have h : 2*(Real.exp (a^2))⁻¹ ≤ tau a := by
      rw [← div_eq_mul_inv,tau,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith [log_floor ha2,Real.add_one_le_exp (a^2),Real.exp_pos (a^2)]
    linarith
  rw [← cost_as_cap p (by positivity),← heat_as_cost]
  have hx : Integrable (fun z => W (grid (4*a)) ((4*a)^2/4) (0+p.σ*z)) noise :=
    W_int (by fun_prop) (by positivity) _
  have hi := (over_int (2*a)).1.div_const 4
  have hu := integral_mono (((noise_int 2).sub hi).const_mul (p.σ^2)) hx (retain p ha hs)
  simp only [Pi.sub_apply] at hu
  rw [integral_const_mul,integral_sub (noise_int 2) hi,integral_div,(over_int _).2,
    show (∫ z, z^2 ∂noise) = 1 from unit_second.2,decodeLoss] at hu
  exact (le_of_eq (by ring)).trans hu
end Wits.Gaussian.V13.Fin.Pack
