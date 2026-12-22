/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13StageDensity
public import Wits.V13MeshInterval
public import Wits.V13AlgoLipschitz

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

def peak (a : Plant) : ℚ := (base a.s a.hs)⁻¹
def densitySlope (a : Plant) (L : ℚ) : ℚ := L * (peak a)^2 * peak a

theorem peak_pos (a : Plant) : 0 < peak a := inv_pos.mpr (base_pos _ _)

theorem height_bound (h : Matches a p) (x : ℝ) : dens p x ≤ peak a := by
  have hx : (0:ℝ) < base a.s a.hs := by exact_mod_cast base_pos _ _
  rw [peak,Rat.cast_inv]
  exact (Stage.dens_le p x).trans ((Quad.density_coarse p).trans
    ((inv_le_inv₀ p.hs hx).mpr (h.s.floor a.hs)))

theorem derivative_bound (p : Parameters) (hx : |x| ≤ M) :
    |deriv (dens p) x| ≤ M*dens p 0/p.σ^2 := by
  rw [(Expansion.density_diff p x).deriv,abs_neg,abs_mul,abs_div,abs_of_pos (Expansion.positive p _),
    abs_of_pos (sq_pos_of_pos p.hs),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul hx
    (Stage.dens_down p (by simp)) (Expansion.positive p _).le ((abs_nonneg _).trans hx)) (sq_nonneg _)

theorem gaussian_lip (h : Matches a p) (hx : |x| ≤ L) (hy : |y| ≤ L) :
    |dens p x - dens p y| ≤ (densitySlope a L:ℝ)*|x-y| := by
  apply Cutoff.mv (fun t => (Expansion.density_diff p t).differentiableAt.hasDerivAt) _ hx hy
  intro t ht
  apply (derivative_bound p ht).trans
  have hk := (abs_nonneg _).trans ht
  have hv : 0 ≤ dens p 0 := (Expansion.positive p _).le
  have hb := height_bound h 0
  have hs : p.σ⁻¹ ≤ (peak a:ℝ) := by
    rw [peak,Rat.cast_inv]
    exact (inv_le_inv₀ p.hs (by exact_mod_cast base_pos _ _)).mpr (h.s.floor a.hs)
  have hp := inv_pos.mpr p.hs
  rw [densitySlope,div_eq_mul_inv,←inv_pow]
  push_cast
  rw [mul_right_comm]
  gcongr

end Wits.Gaussian.V13.Design.Mesh
