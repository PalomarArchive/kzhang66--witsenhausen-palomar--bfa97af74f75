/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PanelRate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Central Fine Function V13.Inverse V13.Refit
variable {p : Parameters} {a b l t v x y q ε c d z r w N : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {C D : Finset ℝ}

theorem round_rate (hx : 0 < x) (hy : x < y) :
    ∀ᶠ N : ℝ in atTop, 0 < N ∧ 0 < ⌈N*x⌉₊ ∧ (⌈N*x⌉₊:ℝ) ≤ N*y := by
  have ht : Tendsto (fun N : ℝ => N*(y-x)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr hy)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1)] with N hn h
  exact ⟨hn,Nat.ceil_pos.mpr (by positivity),by
    linarith only [h,Nat.ceil_lt_add_one (show 0 ≤ N*x by positivity)]⟩

theorem scale_rate (hx : 0 < x) (hN : 0 < N) (h : (⌈N*x⌉₊:ℝ)^4 * z < x^5/720) :
    N^4*z ≤ x/720 := by
  have hi : 0 < (⌈N*x⌉₊:ℝ)^4 := pow_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))) _
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hN hx).le
    (Nat.le_ceil (N*x)) 4) (show 0 ≤ x/720 by positivity)
  apply le_of_mul_le_mul_left _ hi
  refine le_trans ?_ hh
  rw [mul_pow]
  linarith only [mul_lt_mul_of_pos_left h (pow_pos hN 4)]

theorem regular_rate (ht : T ∈ p.canonical) (hab : a < b) (hk : Icc a b ⊆ clear T) :
    panelRate p T a b (active p T a b) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := exists_between hy
  have hx' := (active_nn ht a b).trans_lt hx
  have hL : Tendsto (fun N : ℝ => ⌈N*x⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_mul_const hx')
  filter_upwards [round_rate hx' hxy,hL.eventually (regular_panel ht hab hk hx)]
    with N hN h
  obtain ⟨S,C,hs,hc,hp⟩ := h
  rw [panelAt,(clear_traces ht (hk (left_mem_Icc.mpr hab.le))).2,
    (clear_traces ht (hk (right_mem_Icc.mpr hab.le))).1]
  refine ⟨S,C,hs,le_trans ?_ hN.2.2,(scale_rate hx' hN.1 hp).trans ?_⟩
  · exact_mod_cast hc
  · exact div_le_div_of_nonneg_right hxy.le (by norm_num)

end Wits.Gaussian.V14
