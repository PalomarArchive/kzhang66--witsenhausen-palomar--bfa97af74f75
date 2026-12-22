/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14AllocationChain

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

theorem inner_budget (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hr : 0 < r) (hn : 0 < n) :
    ∃ k : ℕ, (k:ℝ) ≤ jumpConstant p q * (1+r)^2 + 4*r + 2*cap p q + 4 ∧
      ∃ S C, Panel (-r) r (rightLim B (-r)) (leftLim B r) S C ∧ C.card+1 ≤ n+k ∧
        (∫ x in Ioc (-r) r, panelLoss p A B S x) ≤ (totalBands p q)^5/(n:ℝ)^4 := by
  have hf := (jump_count h hm hr.le).1
  obtain ⟨W,hw,hh,ha⟩ := chain_allocation (hf := hf) h hm (neg_lt_self hr) Subset.rfl
  have ht := hh.trans ((sub_le_self _ (cum_bounds p q _).1).trans (cum_bounds p q _).2)
  refine ⟨_,?_,allocate_exact hw ht hn ha⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) _).trans
    (cut_count h hm hr.le hf)

def gate (p : Parameters) (q : ℝ) := 2*(4*jumpConstant p q+4+2*cap p q+6)

theorem gate_large (p : Parameters) (hq : 0 ≤ q) : 2 < gate p q := by
  unfold gate
  linarith only [jumpConstant_pos p hq,cap_pos p hq]

theorem gate_budget (p : Parameters) (hq : 0 ≤ q) (hg : gate p q ≤ cutoff m ^ 2) :
    1 ≤ cutoff m ∧ 0 < m/2 ∧ (m:ℝ) ≤ 3*((m/2:ℕ):ℝ) := by
  have ht := (gate_large p hq).trans_le hg
  have h0 : 0 ≤ cutoff m := by unfold cutoff;positivity
  have h1 : 1 ≤ cutoff m := by nlinarith only [ht,h0]
  have hm : 2 < (m:ℝ) := by rw [← cutoff_pow m];nlinarith only [ht,sq_nonneg (cutoff m^2-1)]
  have hm' : 2 < m := by exact_mod_cast hm
  exact ⟨h1,by omega,by exact_mod_cast (show m ≤ 3*(m/2) by omega)⟩

end Wits.Gaussian.V14
