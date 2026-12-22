/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CellSequence
public import Wits.V13DesignFifth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
open V11
variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}
open V13.Design
variable {c b ε γ ℓ : ℝ} {f g T : ℝ → ℝ} {B : ℕ → ℝ → ℝ}

theorem sum_integral_below {ι : Type} (s : Finset ι) (Y : ι → Set ℝ) {X : Set ℝ}
    (hm : MeasurableSet X) (hy : ∀ i ∈ s, MeasurableSet (Y i) ∧ Y i ⊆ X)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Y i) (Y j))
    (hi : Integrable f) (hf : ∀ x, 0 ≤ f x) :
    ∑ i ∈ s, ∫ x in Y i, f x ≤ ∫ x in X, f x := by
  classical
  have ha (i) (h : i ∈ s) : Integrable ((Y i).indicator f) :=
    hi.indicator (hy i h).1
  calc
    _ = ∑ i ∈ s, ∫ x, (Y i).indicator f x :=
      Finset.sum_congr rfl (fun i ih => (integral_indicator (hy i ih).1).symm)
    _ = ∫ x, ∑ i ∈ s, (Y i).indicator f x := (integral_finsetSum s ha).symm
    _ ≤ ∫ x, X.indicator f x := by
      refine integral_mono (integrable_finsetSum s ha) (hi.indicator hm) ?_
      intro x
      change (∑ i ∈ s, (Y i).indicator f x) ≤ X.indicator f x
      by_cases hh : ∃ i ∈ s, x ∈ Y i
      · obtain ⟨i,his,hx⟩ := hh
        rw [Finset.sum_eq_single_of_mem i his,indicator_of_mem hx,
          indicator_of_mem ((hy i his).2 hx)]
        exact fun j hj hj' => indicator_of_notMem
          (fun hxj => Set.disjoint_left.mp (hd j hj i his hj') hxj hx) _
      · push_neg at hh
        rw [Finset.sum_eq_zero (fun i ih => indicator_of_notMem (hh i ih) f)]
        exact indicator_nonneg (fun x _ => hf x) x
    _ = _ := integral_indicator hm

theorem cells_power {ι : Type} (s : Finset ι) (d : ι → ℝ) (hn : s.Nonempty)
    (hd : ∀ i ∈ s, 0 ≤ d i) :
    (∑ i ∈ s, d i)^5 / (s.card:ℝ)^4 ≤ ∑ i ∈ s, (d i)^5 := by
  have h : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  simpa using holder s d (fun _ => (1:ℝ)) hd (by simp) (by simpa using h)

end Wits.Gaussian.V14
