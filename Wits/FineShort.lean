/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSupply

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

theorem small_budget (ht : T ∈ p.canonical) (a b : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v, a ≤ u → u ≤ v → v ≤ b → v-u < δ →
      Supply p T (Ioc u v) e := by
  let D := rough p T b - rough p T a
  have hc : Continuous (fun h : ℝ => h^2*D) := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t^2*D < e^3 := hc.continuousWithinAt.eventually
    (gt_mem_nhds (by simpa using pow_pos he 3))
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨δ,hδ,?_⟩
  intro u v hu huv hv hl
  rcases huv.eq_or_lt with rfl|hlt
  · rw [Ioc_self]
    exact (Supply.empty p T).increase he.le
  have hg : CellBound p T (rough p T) u v := fun _ _ _ h _ => one_rough ht h
  apply supply_of_cells ht hg hlt.le he.le
  have h' : (v-u)^2*D < e^3 := hsmall (show v-u ∈ Ioo 0 δ from ⟨sub_pos.mpr hlt,hl⟩)
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (rough_increasing ht hv) (rough_increasing ht hu)) (sq_nonneg _)).trans h'.le

end Wits.Gaussian.Fine
