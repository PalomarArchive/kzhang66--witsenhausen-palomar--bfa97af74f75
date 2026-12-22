/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineInside

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

theorem with_exceptions (ht : T ∈ p.canonical) (E : Finset ℝ) (hab : a ≤ b)
    (hc : ∀ x ∈ Ioo a b, x ∉ E → x ∈ clear T) :
    Supply p T (Ioc a b) (bill p T a b) := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty => exact inside ht hab (fun x hx => hc x hx (by simp))
  | @insert x E _ ih =>
    by_cases hx : x ∈ Ioo a b
    · have hl := ih hx.1.le (fun y hy h => hc y ⟨hy.1,hy.2.trans hx.2⟩
        (by simp [hy.2.ne,h]))
      have hr := ih hx.2.le (fun y hy h => hc y ⟨hx.1.trans hy.1,hy.2⟩
        (by simp [hy.1.ne',h]))
      rw [bill_link ht hx.1.le hx.2.le]
      exact hl.join hr ht hx.1.le hx.2.le
    apply ih hab
    intro y hy h
    exact hc y hy (by simp [show y ≠ x by rintro rfl; contradiction,h])

theorem interval_supply (ht : T ∈ p.canonical) (hab : a ≤ b) :
    Supply p T (Ioc a b) (bill p T a b) := by
  apply with_exceptions ht (clear_local ht a b).toFinset hab
  intro x hx hn
  exact by_contra fun hh => hn (((clear_local ht a b).mem_toFinset).mpr ⟨Ioo_subset_Icc_self hx,hh⟩)

end Wits.Gaussian.Fine
