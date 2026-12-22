/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseVanishing

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

theorem tail_limit (p : Parameters) (q : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^4*(∫ x in tailset m, Pzero p q x ∂p.source)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (vanishes p q)
    (fun _ => mul_nonneg (by positivity)
      (integral_nonneg fun _ => by unfold Pzero;positivity)) (old_budget p q)

theorem zero_table (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q) :
    p.cost (fun _ => 0) (p.fit A) ≤ p.k^2*p.σ^2 + (2+q)^2 := by
  have hr := R_zero ((Real.sqrt_nonneg _).trans hm) (input_bounds h hm).2.2.1
  rw [cost,J_row (fitted_cross (Knots.const_ok p 0) h.input)]
  simp only [row,zero_sub,neg_sq]
  rw [integral_add (p.source_moment.1.const_mul _) (integrable_const _),
    integral_const_mul,p.source_moment.2,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hr

theorem two_tails {m k n : ℕ} (hm : 1 ≤ cutoff m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hk : (k:ℝ) ≤ c*(1+cutoff m)^2+4*cutoff m+2*d+4)
    (hn : n ≤ m/2) (h : 2*(4*c+4+2*d+6) ≤ cutoff m ^ 2) :
    n+k+2 ≤ m := by
  let t := cutoff m
  have ht : 1 ≤ t := hm
  have hp : 1 ≤ t^2 := by nlinarith
  have ho : (k:ℝ)+2 ≤ (4*c+4+2*d+6)*t^2 := by
    change (k:ℝ) ≤ c*(1+t)^2+4*t+2*d+4 at hk
    have hh : (1+t)^2 ≤ 4*t^2 := by nlinarith
    have hv : t ≤ t^2 := by nlinarith
    linarith only [hk,mul_le_mul_of_nonneg_left hh hc,mul_le_mul_of_nonneg_left hp hd,hp,hv]
  have hz : 2*((k:ℝ)+2) ≤ (m:ℝ) := by
    rw [← cutoff_pow m]
    change _ ≤ t^4
    change 2*(4*c+4+2*d+6) ≤ t^2 at h
    linarith only [ho,mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  have hk' : 2*(k+2) ≤ m := by exact_mod_cast hz
  omega
end Inverse

end Wits.Gaussian.V13
