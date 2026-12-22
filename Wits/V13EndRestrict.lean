/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndHeight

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

variable {H : ℕ}

theorem height_fits (h : Matches a p) (H : ℕ) :
    (H:ℝ)+2*Real.sqrt (boxBound p H (Knots.size p)) < heightBox a H := by
  have hv : (heightCost a H:ℝ) ≤ (⌈heightCost a H⌉₊:ℝ) := by
    exact cast_ceil (heightCost a H)
  have hs : Real.sqrt (boxBound p H (Knots.size p)) ≤ (⌈heightCost a H⌉₊:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(height_cost h H).trans (hv.trans ?_)⟩
    nlinarith [sq_nonneg (⌈heightCost a H⌉₊:ℝ)]
  unfold heightBox
  push_cast
  linarith only [hs]

theorem unrestricted_cell (h : Matches a p) (q : ℕ) (hx : |x| ≤ H) (hy : |y| ≤ H)
    (hxy : x ≤ y) (u v : ℝ) :
    let A := (output h).U q
    ∃ w z : ℝ, |w| ≤ heightBox a H ∧ |z| ≤ heightBox a H ∧
      segment p A x y w z ≤ segment p A x y u v := by
  intro A
  rcases hxy.eq_or_lt with he|he
  · subst y
    exact ⟨0,0,by simp,by simp,by simp [cost_zero]⟩
  by_cases h₀ : segment p A x y u v ≤ segment p A x y 0 0
  · let d := (v-u)/(y-x)
    let c := u-d*x
    have h₁ : d*x+c = u := by unfold c;ring
    have h₂ : d*y+c = v := by
      unfold c d
      have hne := sub_ne_zero.mpr he.ne'
      field_simp
      ring
    have h₃ (t w : ℝ) : segment p A x y (w*x+t) (w*y+t) =
        ∫ z in x..y, lineBill p A t w z := by
      rw [segment_affine]
      simp only [lineBill,add_comm t]
    have hc : (∫ z in x..y, lineBill p A c d z) ≤ ∫ z in x..y, lineBill p A 0 0 z := by
      rw [←h₃,←h₃,h₁,h₂,zero_mul,zero_mul,add_zero]
      exact h₀
    have hr : Icc x y ⊆ Icc (-(H:ℝ)) H :=
      Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
    obtain ⟨B,hb⟩ := response_exists (p := p) (signal_sq ((output h).along.adm q))
    have ht := endpoint_box hb (moment (output h) q) he hr hc (height_fits h H)
    refine ⟨u,v,?_,?_,le_rfl⟩
    · simpa only [add_comm c,h₁] using (ht x (left_mem_Icc.mpr he.le)).le
    simpa only [add_comm c,h₂] using (ht y (right_mem_Icc.mpr he.le)).le
  exact ⟨0,0,by simp,by simp,(le_of_not_ge h₀)⟩

end Wits.Gaussian.V13.Design.Mesh
