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
def live (k : ℚ) (hs : 0 < σ) := (i : ℕ) × Word (widthQ k hs i)
def atWord (k : ℚ) (hs : 0 < σ) : Env (live k hs) :=
  ⟨fun x => x.1,fun x => bits x.2,fun f => f = fun x => (x.1:ℚ)⟩

def atStage : Env ℕ := ⟨id,fun _ _ => false,fun f => f = fun q : ℕ => (q:ℚ)⟩

theorem word_input (k : ℚ) (hs : 0 < σ) :
    FastN (atWord k hs) (atWord k hs).stage := by
  have h := (at_stage (atWord k hs).stage).few
  exact ⟨Fast.read rfl (fun _ => Fits.nat _) h,h⟩

theorem stage_input : FastN atStage atStage.stage := by
  have h := (at_stage atStage.stage).few
  exact ⟨Fast.read rfl (fun _ => Fits.nat _) h,h⟩

theorem descriptions (k : ℚ) (hs : 0 < σ) :
    ∃ C : ℕ, Batch (atWord k hs) (description (atWord k hs) k hs)
      (fun x => 2^(C*(x.1+1))) :=
  evaluate k hs (word_input k hs)

theorem scoring (k : ℚ) (hs : 0 < σ) :
    ∃ C : ℕ,
      let F := fun x : live k hs => inputs k hs x.1 x.2
      let B := fun x : live k hs => 2^(C*(x.1+1))
      Bill (atWord k hs) F B B ∧ ∀ x, Fits (F x) (B x) := by
  have h := setup_actual k hs (word_input k hs)
  obtain ⟨w,hw,hf⟩ := h.fast_score hs k
  obtain ⟨C,hC⟩ := Few.iff.mp (hf.plus hf.tariffBound)
  have h1 (x : live k hs) : w x ≤ 2^(C*(x.1+1)) :=
    (Nat.le_add_right _ _).trans (hC x)
  have h2 (x : live k hs) : tariff (w x) ≤ 2^(C*(x.1+1)) :=
    (Nat.le_add_left _ _).trans (hC x)
  exact ⟨C,hw.bill.widen h1 h2,fun x => (hw.fits x).mono (h1 x)⟩

theorem headers (k : ℚ) (hs : 0 < σ) :
    ∃ C : ℕ, Batch atStage
      [Column.one (fun q => (widthQ k hs q:ℚ)),Column.one (fun q => Machine.delta q),
        Column.one (fun b => (coverIndex k hs b:ℚ))]
      (fun q => 2^(C*(q+1))) := by
  apply batch_bound
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,
    implies_true,and_true]
  exact ⟨Column.single (fast_width k hs stage_input).1,Column.single
    ((Fast.const (1/2)).pow (stage_input.add (FastN.const 4))),
    Column.single (fast_coverIndex k hs stage_input).1⟩

end Wits.Gaussian.BitCost
