/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitPasses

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

structure Result (d : ℕ) where
  lo : ℚ
  hi : ℚ
  keep : List (Word d)
  next : Bits
  visits : ℕ

/-- One visit is charged for inspecting or generating a word, performing
    a comparison and copying its record. Tables are charged separately.
    The constant covers the fixed work on the threshold and endpoints. -/
def sweep (i : ℕ) (f : Word d → ℚ) (s : Bits) (A : List (Word d)) : Result d :=
  let v := match scan f A with
    | none => 0
    | some x => f x
  let L := saved i v f A
  ⟨v-Machine.delta i/2, v+7*Machine.delta i/2, L, pickWord s L,
   A.length+A.length+A.length+L.length+(short s L).length+12⟩

theorem sweep_exact (ha : AllWords A) (i : ℕ) (f : Word d → ℚ) (s : Bits) :
    let r := sweep i f s A
    r.lo = Machine.lower i f ∧ r.hi = Machine.upper i f ∧ r.keep.toFinset = survivors i f ∧
    r.next = Machine.step i f s ∧ r.visits ≤ 5*(2^d)+12 := by
  obtain ⟨x,hx,he⟩ := ha.score f
  simp only [sweep,hx,he]
  refine ⟨rfl,rfl,ha.save rfl i,ha.next rfl i s,?_⟩
  have h1 : (saved i (minScore f) f A).length ≤ A.length := List.length_filter_le _ _
  have h2 : (short s (saved i (minScore f) f A)).length ≤ (saved i (minScore f) f A).length :=
    List.length_filter_le _ _
  rw [ha.length] at h1 ⊢
  omega

def peak (i d B : ℕ) := B+2*(i+4)+d+32

theorem delta_width (i : ℕ) : Fits (Machine.delta i) (2*(i+4)) := by
  have hf : Fits (1/2:ℚ) 2 := by
    rw [one_div]
    exact (show Fits (2:ℚ) 2 by simpa using Fits.nat 2).inv
  exact hf.pow _

theorem scratch (hf : ∀ v, Fits (F₀ v) B) (i : ℕ) :
    let w := peak i d B
    Fits (minScore F₀) w ∧ Fits (minScore F₀ + 3*Machine.delta i) w ∧
    Fits (Machine.lower i F₀) w ∧ Fits (Machine.upper i F₀) w ∧
    (∀ s, rank s d < 2^w) := by
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp
    (show minScore F₀ ∈ (words _).image F₀ from Finset.min'_mem _ _)
  have h : Fits (minScore F₀) B := hv ▸ hf v
  have h2 : Fits (2:ℚ) 2 := by simpa using Fits.nat 2
  have h3 : Fits (3:ℚ) 3 := by simpa using Fits.nat 3
  have h7 : Fits (7:ℚ) 7 := by simpa using Fits.nat 7
  have he := delta_width i
  unfold peak
  refine ⟨h.mono (by omega),(h.add (h3.mul he)).mono (by omega),?_,?_,?_⟩
  · exact (Binary.sub.fits h (Binary.div.fits he h2)).mono (by omega)
  · exact (h.add (Binary.div.fits (h7.mul he) h2)).mono (by omega)
  intro s
  exact (rank_bound s d).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end Wits.Gaussian.BitCost
