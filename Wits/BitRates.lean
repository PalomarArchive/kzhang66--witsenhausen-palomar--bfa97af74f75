/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitSweep
public import Wits.BitMachine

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

abbrev allowanceAt (C i : ℕ) := 2^(C*(i+1))
structure Rates (k : ℚ) (hs : 0 < σ) (H T S : ℕ) : Prop where
  setup : Batch atStage
    [Column.one (fun q => (widthQ k hs q:ℚ)),Column.one (fun q => Machine.delta q),
      Column.one (fun b => (coverIndex k hs b:ℚ))] (allowanceAt H)
  tables : Batch (atWord k hs) (description (atWord k hs) k hs)
    (fun x => allowanceAt T x.1)
  scores : Bill (atWord k hs) (fun x => inputs k hs x.1 x.2)
    (fun x => allowanceAt S x.1) (fun x => allowanceAt S x.1)
  widths : ∀ i, ∀ v, Fits (inputs k hs i v) (allowanceAt S i)

theorem rates (k : ℚ) (hs : 0 < σ) : ∃ H T S, Rates k hs H T S := by
  obtain ⟨H,h⟩ := headers k hs
  obtain ⟨T,t⟩ := descriptions k hs
  obtain ⟨S,hb,hw⟩ := scoring k hs
  exact ⟨H,T,S,h,t,hb,fun i v => hw ⟨i,v⟩⟩

def stageWork (d H T S i : ℕ) := allowanceAt H i+
  2^d*(allowanceAt T i+allowanceAt S i)+(5*2^d+12)*block (peak i d (allowanceAt S i))
def perWord (d H T S i : ℕ) := allowanceAt H i+
  (allowanceAt T i+allowanceAt S i)+17*block (peak i d (allowanceAt S i))

theorem stage_le (d H T S i : ℕ) : stageWork d H T S i ≤ 2^d*perWord d H T S i := by
  unfold stageWork perWord
  have hp : 1 ≤ (2:ℕ)^d := one_le_pow₀ (by decide)
  rw [mul_add (2^d) (_+_),mul_add (2^d) (allowanceAt H i),← mul_assoc (2^d) 17]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ hp) le_rfl)
    (Nat.mul_le_mul_right _ (by omega))

theorem rate_small (C : ℕ) : Few id (allowanceAt C) :=
  Few.iff.mpr ⟨C,fun _ => le_rfl⟩

theorem fast_rate (k : ℚ) (hs : 0 < σ) (H T S : ℕ) :
    ∃ C : ℕ, ∀ i, perWord (widthQ k hs i) H T S i ≤ allowanceAt C i := by
  have hw : Few id (widthQ k hs) := (fast_width k hs stage_input).2
  have hq : Few id (fun i : ℕ => i+4) := ((at_stage id).plus 4).few
  have hp := (((rate_small S).plus ((Few.const 2).mul hq)).plus hw).plus (Few.const 32)
  have hb := (Few.const 32768).mul ((hp.plus (Few.const 8)).pow 4)
  exact Few.iff.mp (((rate_small H).plus ((rate_small T).plus (rate_small S))).plus
    ((Few.const 17).mul hb))

end Wits.Gaussian.BitCost
