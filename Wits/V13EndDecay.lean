/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndCoarse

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

open Inverse
noncomputable def flatStep (m : ℕ) := 2*(outer m:ℝ) / ((m-2:ℕ):ℝ)
noncomputable def flatError (p : Parameters) (m : ℕ) :=
  lossBound p (Knots.size p) (flatStep m) (outer m)

theorem flatStep_nn (m : ℕ) : 0 ≤ flatStep m := by unfold flatStep; positivity

theorem flatStep_eq (hm : 3 ≤ m) : ((m-2:ℕ):ℝ)*flatStep m = 2*outer m := by
  unfold flatStep
  have h : 0 < m-2 := by omega
  rw [mul_div_cancel₀ _ (by positivity)]

theorem cutoff_large : Tendsto cutoff atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp tendsto_natCast_atTop_atTop

theorem radius_upper (hm : 1 ≤ cutoff m) : (outer m:ℝ) ≤ 2*cutoff m := by
  rw [outer_eq]
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ cutoff m)).le.trans (by linarith)

theorem cap_positive (p : Parameters) : 0 < Knots.cap p (Knots.size p) := by
  have hh := p.hk
  have hs := p.hs
  exact Knots.cap_pos p (by unfold Knots.size;positivity)

theorem coarse_upper (p : Parameters) (hm : 4 ≤ m) (hr : 1 ≤ cutoff m) :
    flatError p m ≤ 32*p.k^2*(4+Knots.cap p (Knots.size p))/(cutoff m)^2 := by
  let r := cutoff m
  let z := Knots.cap p (Knots.size p)
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hz : 0 < z := cap_positive p
  have hc : (outer m:ℝ) ≤ 2*r := radius_upper hr
  have hn : r^4 ≤ 2*((m-2:ℕ):ℝ) := by
    unfold r
    rw [cutoff_pow]
    exact_mod_cast (show m ≤ 2*(m-2) by omega)
  have h₁ : flatStep m ≤ 8/r^3 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(m-2:ℕ) by exact_mod_cast (show 0 < m-2 by omega))
    rw [flatStep_eq (by omega),←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hn,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ r^3)]
  have h₂ : 2*(2*(outer m:ℝ)+z) ≤ 2*(4+z)*r := by
    linarith only [hc,mul_le_mul_of_nonneg_left (show 1 ≤ r from hr) hz.le]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*p.k^2))
    h₂ (by positivity) (by positivity)).trans_eq
  change _ = 32*p.k^2*(4+z)/r^2
  field_simp
  ring

theorem flat_limit (p : Parameters) :
    Tendsto (flatError p) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp cutoff_large
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hh.const_div_atTop (32*p.k^2*(4+Knots.cap p (Knots.size p)))) ?_ ?_
  · exact .of_forall fun m => by
      have h := flatStep_nn m
      have hz := cap_positive p
      unfold flatError lossBound
      positivity
  filter_upwards [eventually_ge_atTop 4,cutoff_large.eventually (eventually_ge_atTop 1)]
    with m hm hr
  exact coarse_upper p hm hr

end Wits.Gaussian.V13.Design.Mesh
