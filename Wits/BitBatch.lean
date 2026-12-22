/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitBilling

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

/-- A column, indexed over a finite rational grid or a range of naturals. -/
structure Column (ι : Type) where
  Index : Type
  cells : ι → Finset Index
  label : Index → ℚ
  val : ι → Index → ℚ

namespace Column
def one (f : ι → ℚ) : Column ι :=
  ⟨ℕ,fun _ => Finset.range 1,Nat.cast,fun i _ => f i⟩
def line (n : ι → ℕ) (f : ι → ℕ → ℚ) : Column ι :=
  ⟨ℕ,rangeOf n,Nat.cast,f⟩
def field (m n : ι → ℕ) (f : ι → ℤ → ℚ) : Column ι :=
  ⟨ℤ,gridOf m n,Int.cast,f⟩
def cellsOf (a : Column ι) (i : ι) := (a.cells i).card
def env (a : Column ι) (X : Env ι) := X.push a.cells a.label
def entry (a : Column ι) (z : Inside a.cells) := a.val z.1.1 z.1.2
def Good (X : Env ι) (a : Column ι) :=
  Few X.stage a.cellsOf ∧ Fast (a.env X) a.entry

theorem single (hf : Fast X f) : Good X (one f) :=
  ⟨by simp only [cellsOf,one,Finset.card_range];exact Few.const 1,hf.lift _ _⟩

theorem seq {v : ι → ℕ → ℚ} (hn : FastN X n)
    (hf : Fast (X.range n) (fun z => v z.1.1 z.1.2)) : Good X (line n v) :=
  ⟨by change Few X.stage (fun i => (Finset.range (n i)).card)
      simp only [Finset.card_range];exact hn.2,hf⟩

theorem grid (hm : FastN X m) (hn : FastN X n)
    (hf : Fast (X.grid m n) (fun z => v z.1.1 z.1.2)) : Good X (field m n v) :=
  ⟨grid_cost hm.2 hn.2,hf⟩

/-- Width, work and serialization are charged separately for every cell. -/
def Checked (X : Env ι) (a : Column ι) (w : ι → ℕ) :=
  Bill (a.env X) a.entry (w ∘ parent a.cells) (tariff ∘ w ∘ parent a.cells) ∧
    ∀ z, Fits (a.entry z) (w (parent a.cells z))

def total (a : Column ι) (w : ι → ℕ) (i : ι) :=
  (a.cellsOf i+1)*(tariff (w i)+block (w i+a.cellsOf i+1))

theorem checked {a : Column ι} (h : Good X a) :
    ∃ w, Checked X a w ∧ Few X.stage (a.total w) := by
  obtain ⟨hc,hf⟩ := h
  obtain ⟨w,hw,hr⟩ := uniform (X := X) (I := a.cells) (tag := a.label) hf
  refine ⟨w,⟨hr.bill,hr.fits⟩,?_⟩
  exact (hc.plus (Few.const 1)).mul (hw.tariffBound.plus
    ((Few.const 32768).mul ((((hw.plus hc).plus (Few.const 1)).plus (Few.const 8)).pow 4)))
end Column

inductive Batch (X : Env ι) : List (Column ι) → (ι → ℕ) → Prop where
  | nil : Batch X [] (fun _ => 0)
  | cons {a as w t} : Column.Checked X a w → Batch X as t →
      Batch X (a::as) (fun i => a.total w i+t i)
  | upper {as t s} : Batch X as t → (∀ i, t i ≤ s i) → Batch X as s

theorem batch_bound {as : List (Column ι)} (h : ∀ a ∈ as, Column.Good X a) :
    ∃ C : ℕ, Batch X as (fun i => 2^(C*(X.stage i+1))) := by
  induction as with
  | nil => exact ⟨0,Batch.nil.upper (fun _ => Nat.zero_le _)⟩
  | cons a as ih =>
    obtain ⟨w,ha,hw⟩ := Column.checked (h a (by simp))
    obtain ⟨D,hd⟩ := ih (fun x hx => h x (by simp [hx]))
    have hf : Few X.stage (fun i => 2^(D*(X.stage i+1))) := Few.iff.mpr ⟨D,fun _ => le_rfl⟩
    obtain ⟨C,hC⟩ := Few.iff.mp (hw.plus hf)
    exact ⟨C,(Batch.cons ha hd).upper hC⟩

end Wits.Gaussian.BitCost
