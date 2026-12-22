/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Ddecay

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
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

def energyCeiling (p : Parameters) (q : ℝ) :=
  p.k^2/64 * p.σ⁻¹ * (curvatureCeiling p q)^2
def amplitude (p : Parameters) (q : ℝ) :=
  (1+energyCeiling p q) * widthCeiling p q ^ 2

theorem energy_nn (p : Parameters) (q : ℝ) : 0 ≤ energyCeiling p q := by
  have hp := p.hs
  unfold energyCeiling
  positivity

theorem energy_le (p : Parameters) (hq : 0 ≤ q) :
    p.k^2/64*dens p 0*(C2 p q)^2 ≤ energyCeiling p q := by
  have hp := p.hs
  exact mul_le_mul (mul_le_mul_of_nonneg_left (dens_upper p) (by positivity))
    (pow_le_pow_left₀ (C2_pos p hq).le (curvature_ceiling p hq) 2) (sq_nonneg _) (by positivity)

theorem band_amplitude (p : Parameters) (hq : 0 ≤ q) (j : ℤ) :
    bandWeight p q j * (2+|(j:ℝ)|)^2 ≤ amplitude p q := by
  have hh := energy_nn p q
  have ha : energyCeiling p q ≤ (1+energyCeiling p q)^5 := by
    have h0 : 1 ≤ 1+energyCeiling p q := le_add_of_nonneg_right hh
    simpa using ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) :
      energyCeiling p q ≤ 1+energyCeiling p q).trans
        (by simpa using pow_le_pow_right₀ h0 (by decide : 1 ≤ 5)))
  have hb : 0 ≤ amplitude p q := by unfold amplitude;positivity
  by_contra! h
  have hc := pow_lt_pow_left₀ h hb (by decide : 5 ≠ 0)
  apply not_le.mpr hc
  rw [mul_pow,(band_eq p q j).2,amplitude,mul_pow,← pow_mul]
  have hd := density_pos0 p
  have h' := mul_le_mul ((energy_le p hq).trans ha) (decay_power p q j)
    (by positivity) (by positivity)
  rw [← pow_mul (widthCeiling p q)]
  refine le_trans (le_of_eq ?_) h'
  unfold weight5 V13.Inverse.upper
  ring

end Wits.Gaussian.V14
