/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14EdgeMass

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

theorem rough_panel (ht : T ∈ p.canonical) (hab : a < b)
    (hi : Icc a b ⊆ Icc (-r) r) (hw : edgeMass p T a b ≤ w) (hN : 0 < N)
    (hy : w ≤ y/720) (hf : allowance p r ≤ N*(y-w)) :
    panelAt p T a b y N := by
  have hr : 0 ≤ r := by
    obtain ⟨h1,h2⟩ := hi (left_mem_Icc.mpr hab.le)
    linarith
  have h := V13.Tail.self_best ht
  have hm := signal_size ht
  have hd := (jump_count h hm hr).1
  obtain ⟨W,hW,hb,ha⟩ := chain_allocation (hf := hd) h hm hab hi
  obtain ⟨S,C,hs,hc,hp⟩ := allocate_exact hW le_rfl (Nat.ceil_pos.mpr (mul_pos hN hW)) ha
  have hl := (show W ≤ edgeMass p T a b from hb).trans hw
  refine ⟨S,C,hs,?_,(slack_cost hN hW hp).trans (hl.trans hy)⟩
  let k := (inside (stateCuts p (2*p.σ) r T hd) a b).card
  have hc' : (C.card:ℝ)+1 ≤ (⌈N*W⌉₊:ℝ)+((k:ℝ)+1) := by exact_mod_cast hc
  have hk : (k:ℝ)+1+1 ≤ allowance p r := by
    have h1 : (k:ℝ) ≤ ((stateCuts p (2*p.σ) r T hd).card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    unfold allowance
    linarith only [h1,cut_count h hm hr hd]
  linarith only [hc',hk,hf,mul_le_mul_of_nonneg_left hl hN.le,
    Nat.ceil_lt_add_one (mul_pos hN hW).le]

theorem cheap_edge (ht : T ∈ p.canonical) (hab : a < b) (he : edgeMass p T a b < ε)
    (hε : 0 < ε) : panelRate p T a b (720*ε) := by
  intro y hy
  have hd : 0 < y-ε := by linarith
  have ha : Tendsto (fun N : ℝ => N*(y-ε)) atTop atTop := tendsto_id.atTop_mul_const hd
  let r := |a|+|b|
  have hi : Icc a b ⊆ Icc (-r) r :=
    Icc_subset_Icc (by unfold r;linarith [neg_abs_le a,abs_nonneg b])
      (by unfold r;linarith [le_abs_self b,abs_nonneg a])
  filter_upwards [eventually_gt_atTop 0, ha.eventually (eventually_ge_atTop (allowance p r))]
    with N hn h
  exact rough_panel ht hab hi he.le hn (by linarith) h

end Wits.Gaussian.V14
