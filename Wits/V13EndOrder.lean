/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndOutput
public import Wits.V13EndPartials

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

/-- Natural number of the paper's stage, before zero-based indexing. -/
def orderM (m : ℕ) := Nat.clog 2 (m^6)

theorem log_round (hm : 3 ≤ m) :
    orderM m = ⌈6*Real.logb 2 (m:ℝ)⌉₊ := by
  have h₀ : 0 < m := by omega
  have he (i : ℕ) : ⌈6*Real.logb 2 (m:ℝ)⌉₊ ≤ i ↔ orderM m ≤ i := by
    rw [Nat.ceil_le,show 6*Real.logb 2 (m:ℝ) = Real.logb 2 ((m:ℝ)^6) by
      rw [Real.logb_pow];norm_num,
      Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast,
      orderM,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    norm_cast
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem step_index (hm : 3 ≤ m) : orderM m - 1 + 1 = orderM m := by
  have hx : 1 < m^6 := one_lt_pow₀ (by omega : 1 < m) (by decide)
  have hz : 0 < orderM m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (by simpa using hx)
  omega

theorem tol_bound (hm : 3 ≤ m) :
    4*η (orderM m-1) ≤ 1/(m:ℝ)^6 := by
  have h₁ := step_index hm
  have h₂ : (m:ℝ)^6 ≤ 2^orderM m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (m^6)
  have h₀ : 0 < m := by omega
  have hz : orderM m-1+4 = orderM m+3 := by omega
  rw [η,hz,pow_add,div_pow,one_pow]
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) h₂)
  have hd : (0:ℝ) < 2^orderM m := by positivity
  have hq := one_div_pos.mpr hd
  linarith only [hq]

theorem order_large : Tendsto (fun m => orderM m-1) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_gt_atTop (2^i)] with m hm
  have he : i < orderM m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (hm.trans_le (Nat.le_self_pow (by decide) m))
  omega

end Wits.Gaussian.V13.Design.Mesh
