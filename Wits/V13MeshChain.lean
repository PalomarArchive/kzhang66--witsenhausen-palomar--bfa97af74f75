/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotConvergence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}

abbrev Route := List (ℕ × ℕ)
abbrev Matrix := ℕ → ℕ → ℚ
abbrev Entry := ℚ × Route

/-- Edges are recorded from the last interval to the first. -/
inductive Chain : ℕ → ℕ → Route → Prop where
  | start : Chain 0 0 []
  | add {s i j : ℕ} {R : Route} : Chain s i R → i ≤ j → Chain (s+1) j ((i,j)::R)

def total {α : Type} [AddMonoid α] (f : ℕ → ℕ → α) (R : Route) :=
  (R.map fun e => f e.1 e.2).sum

variable {R : Route}

theorem total_step {α : Type} [AddMonoid α] (c : ℕ → ℕ → α) (i j : ℕ) (R : Route) :
    total c ((i,j)::R) = c i j + total c R := by simp [total]

theorem chain_length (h : Chain s j R) : R.length = s := by
  induction h with
  | start => rfl
  | add _ _ ih => exact congrArg Nat.succ ih

theorem chain_edge (h : Chain s j R) {x y : ℕ} (he : (x,y) ∈ R) :
    x ≤ y ∧ y ≤ j := by
  induction h with
  | start => simp at he
  | add h hij ih =>
    rcases List.mem_cons.mp he with h|h
    · cases h
      exact ⟨hij,le_rfl⟩
    exact ⟨(ih h).1,(ih h).2.trans hij⟩

theorem first_edge (h : Chain 1 j R) : R = [(0,j)] := by
  cases h with
  | add h _ => cases h;rfl

def arg (f : ℕ → ℚ) (j : ℕ) : ℕ :=
  let I := Finset.range (j+1)
  let hi : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let u := (I.image f).min' (hi.image f)
  (I.filter fun i => f i = u).min' (by
    obtain ⟨i,h₁,h₂⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hi.image f))
    exact ⟨i,Finset.mem_filter.mpr ⟨h₁,h₂⟩⟩)

theorem arg_spec (f : ℕ → ℚ) (j : ℕ) :
    arg f j ≤ j ∧ ∀ i ≤ j, f (arg f j) ≤ f i := by
  let I := Finset.range (j+1)
  have hi : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let u := (I.image f).min' (hi.image f)
  have h : arg f j ∈ I.filter (fun i => f i = u) := Finset.min'_mem _ _
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp h
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hl),fun i hij => ?_⟩
  rw [hr]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_of_le hij)))

end Wits.Gaussian.V13.Design.Mesh
