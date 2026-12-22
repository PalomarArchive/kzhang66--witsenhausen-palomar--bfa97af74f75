/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {U H : ℕ → ℝ → ℝ} {L : ℕ → ℕ} {V : ℝ → ℝ}

theorem sort_level (ht : T ∈ p.canonical) (ha : Admissible p.source S (p.fit T)) (hl : levels N S) :
    ∃ V, Admissible p.source V (p.fit T) ∧ levels N V ∧ Monotone V ∧
      p.cost V (p.fit T) ≤ p.cost S (p.fit T) := by
  obtain ⟨A,hA,hs⟩ := hl
  let R' := R (p.fit T)
  choose V hv he using fun x => Finset.exists_min_image A
    (row (p.k^2) R' x) ⟨_,hs 0⟩
  have hm : Monotone V := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl|h
    · exact le_rfl
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (show 0 < 2*p.k^2*(y-x) by
      exact mul_pos (mul_pos (by norm_num) p.Kpos) (sub_pos.mpr h))
    rw [← exchange _ R' x y (V x) (V y)]
    linarith only [he x _ (hv y),he y _ (hv x)]
  have hl' : levels N V := ⟨A,hA,hv⟩
  have ha' := Resolution.admissible_levels ht hm hl'
  refine ⟨V,ha',hl',hm,?_⟩
  rw [cost,J_row ha',J_row ha]
  exact integral_mono (row_int ha' _) (row_int ha _) (fun x => he x _ (hs x))

def fixedSet (p : Parameters) (T : ℝ → ℝ) (N : ℕ) : Set ℝ :=
  {c | ∃ S, Admissible p.source S (p.fit T) ∧ levels N S ∧
    (N:ℝ)^2*(p.cost S (p.fit T)-p.optimum) = c}

theorem fixed_trial (ht : T ∈ p.canonical) (hn : 0 < N) :
    ∃ S, Admissible p.source S (p.fit T) ∧ levels N S ∧ Monotone S ∧
      ∀ c ∈ fixedSet p T N, (N:ℝ)^2*(p.cost S (p.fit T)-p.optimum) < c+η N := by
  have hn' : (fixedSet p T N).Nonempty := ⟨_,_,Resolution.free_admissible ht hn,
    Resolution.free_levels p T hn,rfl⟩
  have hb : BddBelow (fixedSet p T N) := by
    refine ⟨0,?_⟩
    rintro _ ⟨S,h,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cost_lower p.Kpos h))
  obtain ⟨c,⟨S,h,hl,rfl⟩,hc⟩ := exists_lt_of_csInf_lt hn'
    (lt_add_of_pos_right _ (eta_pos N))
  obtain ⟨V,ha,hv,hm,hc'⟩ := sort_level ht h hl
  refine ⟨V,ha,hv,hm,?_⟩
  intro d hd
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub hc' le_rfl) (sq_nonneg _))
    (hc.trans_le (add_le_add_left (csInf_le hb hd) _))

end Wits.Gaussian.Fine
