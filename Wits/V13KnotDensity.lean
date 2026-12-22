/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotGrowth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

open Real (sqrt exp)
theorem decay_pos (p : Parameters) (x : ℝ) : 0 < decay p x := Real.exp_pos _
theorem decay_antitone (p : Parameters) (hx : |x| ≤ |y|) : decay p y ≤ decay p x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sq_abs] at hh
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg hh) (by positivity)

theorem dens_formula (p : Parameters) (x : ℝ) :
    dens p x = (sqrt (2*Real.pi)*p.σ)⁻¹*exp (-x^2/(2*p.σ^2)) := by
  have hv : dens p x = (sqrt (2*Real.pi*p.σ^2))⁻¹*exp (-(x-0)^2/(2*p.σ^2)) := rfl
  rw [hv,sub_zero,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq p.hs.le]

theorem aux_formula (p : Parameters) (x : ℝ) :
    dens (aux p) x = (sqrt (2*Real.pi)*(sqrt 3*p.σ))⁻¹*decay p x := by
  rw [dens_formula,aux,decay]
  dsimp
  rw [mul_pow (sqrt 3),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring_nf

theorem split_density (p : Parameters) (x : ℝ) :
    dens p x = basic p*decay p x*dens (aux p) x^2 := by
  have hs := p.hs
  have hp : 0 < sqrt (2*Real.pi) := by positivity
  have ht : 0 < sqrt 3 := by positivity
  rw [dens_formula,aux_formula,basic,decay,mul_pow,←Real.exp_nat_mul]
  rw [show -x^2/(2*p.σ^2) = -x^2/(6*p.σ^2)+(2:ℕ)*(-x^2/(6*p.σ^2)) by push_cast;ring,
      Real.exp_add]
  field_simp
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def width (p : Parameters) := 4*p.σ*sqrt (3*Real.pi/2)
theorem width_pos (p : Parameters) : 0 < width p := by
  have := p.hs
  unfold width
  positivity
theorem width_eq (p : Parameters) :
    width p = sqrt (2*Real.pi)*(spread p).σ := by
  have := p.hs
  refine (sq_eq_sq₀ (width_pos p).le (by have := (spread p).hs;positivity)).mp ?_
  rw [width,spread]
  dsimp
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),
    Real.sq_sqrt (by positivity : 0 ≤ 3*Real.pi/2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem spread_eq (p : Parameters) (x : ℝ) :
    decay p x = width p * dens (spread p) (2*x) := by
  rw [dens_formula,← width_eq,←mul_assoc,mul_inv_cancel₀ (width_pos p).ne',one_mul,decay]
  congr 1
  dsimp [spread]
  rw [mul_pow (_ * _) (p.σ),mul_pow (2:ℝ) (sqrt 3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem peak_eq (p : Parameters) : width p * (spread p).maxDensity = 1 := by
  rw [maxDensity,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq (spread p).hs.le,
    ←width_eq,mul_inv_cancel₀ (width_pos p).ne']
end Knots

end Wits.Gaussian.V13
