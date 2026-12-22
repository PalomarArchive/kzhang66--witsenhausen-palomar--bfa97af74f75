/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitBatch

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

open Column

abbrev editsAt (X : Env ι) (M : ℕ → ℕ) (k σ : ℚ) := fun i =>
  updateValue k σ (rad X M i) (sz X M i) (st X M i) (X.stream i)

def tables (X : Env ι) (M : ℕ → ℕ) (k σ : ℚ) : List (Column ι) :=
  [Column.one (fun i => (rad X M i:ℚ)),
   Column.one (fun i => (os X M σ i:ℚ)),
   Column.one (fun i => (st X M i:ℚ)),
   Column.one (fun i => (sz X M i:ℚ)),
   Column.one (fun i => gridScore k σ (X.stage i) (M (X.stage i)) (X.stream i)),
   field (rad X M) (os X M σ) (values X M σ),
   field (rad X M) (st X M) (rows X M σ k),
   line (sz X M) (fun _ => atIndex),
   line (sz X M) (editsAt X M k σ)]

theorem Setup.outputs (h : Setup X M) (k : ℚ) (hs : 0 < σ) :
    ∀ a ∈ tables X M k σ, Column.Good X a := by
  have hj := range_input h.Nfast
  have ha := (h.lift (rangeOf (sz X M)) Nat.cast).edits hj k σ
  have hr := (h.lift (gridOf (rad X M) (st X M)) Int.cast).action_fast hs
    (grid_input h.radius h.states) k
  simp only [tables,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,
    implies_true,and_true]
  exact ⟨single h.radius.1,single (h.obs hs).1,single h.states.1,single h.Nfast.1,
    single (h.fast_score hs k),Column.grid h.radius (h.obs hs) (h.receiver hs).1,
    Column.grid h.radius h.states hr,Column.seq h.Nfast hj.lookup,Column.seq h.Nfast ha.1⟩

def description (X : Env ι) (k : ℚ) (hs : 0 < σ) :=
  Column.one (fun i => (widthQ k hs (X.stage i):ℚ)) ::
  Column.one (fun i => Machine.delta (X.stage i)) ::
  tables X (cutoffQ k hs) k σ

theorem fast_width (k : ℚ) (hs : 0 < σ) (hq : FastN X X.stage) :
    FastN X (widthQ k hs ∘ X.stage) :=
  (FastN.const 2).mul ((fast_padded k hs hq (at_stage X.stage)).pow 2)

theorem evaluate (k : ℚ) (hs : 0 < σ) (hq : FastN X X.stage) :
    ∃ C : ℕ, Batch X (description X k hs) (fun i => 2^(C*(X.stage i+1))) := by
  apply batch_bound
  have he := (Fast.const (1/2)).pow (hq.add (FastN.const 4))
  rw [description,List.forall_mem_cons,List.forall_mem_cons]
  exact ⟨single (fast_width k hs hq).1,single he,(setup_actual k hs hq).outputs k hs⟩

end Wits.Gaussian.BitCost
