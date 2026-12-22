/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PanelTail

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

def roughCost (p : Parameters) (q : ℝ) :=
  3^4*(totalBands p q)^5 + ∫ x, |x|^16*Pzero p q x ∂p.source

theorem large_budget (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hg : gate p q ≤ cutoff m ^ 2) :
    ∃ S C, Monotone S ∧ affineAway S C ∧ C.card < m ∧ Signal p S ∧
      (m:ℝ)^4*(p.cost S (p.fit A) - p.cost B (p.fit A)) ≤ roughCost p q := by
  have hq := (Real.sqrt_nonneg _).trans hm
  obtain ⟨hr,hn,hh⟩ := gate_budget p hq hg
  obtain ⟨k,hk,S,C,hs,hc,hp⟩ := inner_budget h hm (zero_lt_one.trans_le hr) hn
  have hu := two_tails hr (jumpConstant_pos p hq).le (cap_pos p hq).le hk le_rfl hg
  refine ⟨S,_,hs.inc,hs.extend,?_,hs.signal p,?_⟩
  · have h1 := Finset.card_insert_le (-cutoff m) (insert (cutoff m) C)
    have h2 := Finset.card_insert_le (cutoff m) C
    omega
  · have hb := (cum_bounds p q 0).1.trans (cum_bounds p q 0).2
    rw [split_gap h (hs.signal p) m,mul_add]
    exact add_le_add (rescale_four hn hh (pow_nonneg hb 5) hp)
      ((edge_bound h hm hs).trans (uniform_tail p q m))

theorem small_budget (hg : cutoff m ^ 2 < gate p q) : (m:ℝ)^4 ≤ (gate p q)^8 := by
  have hh := pow_le_pow_left₀ (sq_nonneg _) hg.le 8
  rw [← cutoff_pow m]
  exact le_trans (le_of_eq (by ring : (cutoff m ^ 4)^4 = (cutoff m ^ 2)^8)) hh

def smallCost (p : Parameters) (q : ℝ) := (gate p q)^8 * (p.k^2*p.σ^2+(2+q)^2)

theorem zero_budget (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hg : cutoff m ^ 2 < gate p q) :
    (m:ℝ)^4*(p.cost (fun _ => 0) (p.fit A) - p.cost B (p.fit A)) ≤ smallCost p q := by
  have hh : 0 ≤ p.cost B (p.fit A) := by
    rw [cost,J_row (fitted_cross h.output h.input)]
    exact integral_nonneg fun x => bill_nn p A x _
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hh).trans (zero_table h hm))
    (by positivity : (0:ℝ) ≤ (m:ℝ)^4)).trans
      (mul_le_mul_of_nonneg_right (small_budget hg) (by positivity))

end Wits.Gaussian.V14
