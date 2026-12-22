/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitScan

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
variable {B i d : ℕ} {F₀ : Word d → ℚ} {z : ℚ} {old : Bits} {A : List (Word d)}

def AllWords (s : List (Word d)) := (∀ x, x ∈ s) ∧ s.Nodup
theorem AllWords.length (h : AllWords A) : A.length = 2^d := by
  have he : A.toFinset = words d := by ext x;simp [words,h.1]
  rw [← List.toFinset_card_of_nodup h.2,he,total_words]

def saved (i : ℕ) (z : ℚ) (f : Word d → ℚ) (A : List (Word d)) :=
  A.filter (fun x => decide (f x ≤ z + 3*Machine.delta i))
def short (s : Bits) (A : List (Word d)) :=
  A.filter (fun x => decide (rank s d ≤ rank (bits x) d))
def pickWord (s : Bits) (A : List (Word d)) : Bits :=
  match scan (fun v : Word d => rank (bits v) d) (short s A) with
  | none => fun _ => false
  | some v => bits v

theorem AllWords.score (h : AllWords A) (f : Word d → ℚ) :
    ∃ x, scan f A = some x ∧ f x = minScore f :=
  scan_finite f (words d) A (fun x => by simp [h.1,words]) (by simp [words])

theorem AllWords.save (h : AllWords A) (hz : z = minScore F₀) (i : ℕ) :
    (saved i z F₀ A).toFinset = survivors i F₀ := by
  ext x
  simp [saved,survivors,words,h.1,hz]

theorem AllWords.next (h : AllWords A) (hz : z = minScore F₀) (i : ℕ) (s : Bits) :
    pickWord s (saved i z F₀ A) = Machine.step i F₀ s := by
  let L := short s (saved i z F₀ A)
  let R := fun v : Word d => rank (bits v) d
  have he (x) : x ∈ L ↔ x ∈ eligible i F₀ s := by
    simp [L,short,saved,eligible,survivors,words,h.1,hz,and_comm]
  by_cases hn : (numbers i F₀ s).Nonempty
  · have ha : (eligible i F₀ s).Nonempty := Finset.image_nonempty.mp hn
    obtain ⟨x,hx,hr⟩ := scan_finite R _ L he ha
    change rank (bits x) d = (numbers i F₀ s).min' hn at hr
    rw [Machine.step,dif_pos hn,← hr,readRank_exact]
    unfold pickWord
    rw [show scan R L = some x from hx]
  have h0 : L = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    exact hn ⟨_,Finset.mem_image_of_mem R ((he v).mp hv)⟩
  rw [Machine.step,dif_neg hn]
  unfold pickWord
  rw [show scan R L = none from (scan_none _ _).mpr h0]

end Wits.Gaussian.BitCost
