/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitOutputs

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}
variable {l N : ι → ℕ} {v : ι → ℤ → ℚ} {u : ι → ℚ}
variable {M : ℕ → ℕ}

open Machine
variable {β : Type} [LinearOrder β]

def scan (key : α → β) : List α → Option α
  | [] => none
  | x::xs => match scan key xs with
    | none => some x
    | some y => some (if key x ≤ key y then x else y)

theorem scan_none (key : α → β) (s : List α) : scan key s = none ↔ s = [] := by
  cases s with
  | nil => simp [scan]
  | cons x xs => rw [scan];split <;> simp

theorem scan_some (key : α → β) (s : List α) {x : α} (hx : scan key s = some x) :
    x ∈ s ∧ ∀ y ∈ s, key x ≤ key y := by
  induction s generalizing x with
  | nil => simp [scan] at hx
  | cons a s ih =>
    rw [scan] at hx
    cases he : scan key s with
    | none =>
      rw [he] at hx
      have hs := (scan_none key s).mp he
      simp only [Option.some.injEq] at hx
      simp [hs,hx]
    | some b =>
      have hi := ih he
      rw [he] at hx
      by_cases ha : key a ≤ key b
      · simp only [if_pos ha,Option.some.injEq] at hx
        subst x
        exact ⟨by simp,fun y hy => (List.mem_cons.mp hy).elim
          (fun h => by rw [h]) (fun h => ha.trans (hi.2 y h))⟩
      simp only [if_neg ha,Option.some.injEq] at hx
      subst x
      exact ⟨List.mem_cons_of_mem _ hi.1,fun y hy => (List.mem_cons.mp hy).elim
        (fun h => by rw [h];exact le_of_not_ge ha) (hi.2 y)⟩

theorem scan_finite (key : α → β) (A : Finset α) (s : List α)
    (h : ∀ x, x ∈ s ↔ x ∈ A) (ha : A.Nonempty) :
    ∃ x, scan key s = some x ∧ key x = (A.image key).min' (ha.image _) := by
  cases he : scan key s with
  | none =>
    obtain ⟨x,hx⟩ := ha
    have hm := (h x).mpr hx
    rw [(scan_none key s).mp he] at hm
    simp at hm
  | some x =>
    obtain ⟨hx,hb⟩ := scan_some key s he
    refine ⟨x,rfl,le_antisymm ?_ (Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((h x).mp hx)))⟩
    obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp (Finset.min'_mem _ (ha.image key))
    exact (hb y ((h y).mpr hy)).trans_eq hy'

end Wits.Gaussian.BitCost
