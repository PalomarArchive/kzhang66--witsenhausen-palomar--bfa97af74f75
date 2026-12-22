/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitLoops

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}

theorem range_input (hn : FastN X n) : FastN (X.range n) (arg (rangeOf n)) := by
  have hc : Few (X.range n).stage (arg (rangeOf n)) :=
    (hn.2.restrict (parent (rangeOf n))).from_le (fun z => (Finset.mem_range.mp z.2).le)
  exact ⟨Fast.read (Or.inl rfl) (fun _ => Fits.nat _) hc,hc⟩

theorem grid_cost (hm : Few q m) (hn : Few q n) :
    Few q (fun i => (labels (m i) (n i)).card) := by
  simp only [label_count]
  exact ((Few.const _).mul hm).mul (hn.plus (Few.const 1))

theorem grid_input (hm : FastN X m) (hn : FastN X n) :
    FastZ (X.grid m n) (arg (gridOf m n)) := by
  let W := fun i => m i * (n i+1)
  have hh : Few X.stage W := hm.2.mul (hn.2.plus (Few.const 1))
  refine Fast.read (Or.inl rfl) ?_ (hh.restrict (parent (gridOf m n)))
  intro z
  apply Fits.integer
  obtain ⟨hx,hy⟩ := Finset.mem_Ico.mp z.2
  apply le_trans (abs_le.mpr ⟨hx,hy.le⟩)
  simp only [Function.comp_apply,parent,W,edge]
  exact_mod_cast (Nat.lt_two_pow_self (n := m z.1.1*(n z.1.1+1))).le

theorem choice_input (hm : FastN X m) (hn : FastN X n) :
    Fast (X.choices m n) (arg (possible m n)) := by
  have hw := ((((Few.const 2).mul hm.2).mul (hn.2.plus (Few.const 1))).plus hn.2).plus (Few.const 3)
  exact Fast.read (Or.inl rfl) (fun z => signal_fits z.2) (hw.restrict (parent (possible m n)))

theorem choice_bound (hm : FastN X m) (_hn : FastN X n) :
    Small (X.choices m n).stage (arg (possible m n)) := by
  apply ((hm.2.small.div 2).restrict (parent (possible m n))).bound
  intro z
  have hh := nodes_bound (m := m z.1.1) (n := n z.1.1) (v := z.1.2) z.2
  change |z.1.2| ≤ (m z.1.1:ℚ)/2
  rw [le_div_iff₀ (by norm_num)] at hh ⊢
  exact_mod_cast hh

theorem Small.step (h : Small q f) (n : ι → ℕ) :
    Small q (fun i => f i/((n i:ℚ)+1)) := by
  apply h.abs.bound
  intro i
  rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < n i+1)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (by positivity))

end Wits.Gaussian.BitCost
