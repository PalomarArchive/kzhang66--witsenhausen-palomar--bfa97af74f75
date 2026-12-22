/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitGates

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000

structure Env (ι : Type) where
  stage : ι → ℕ
  stream : ι → Bits
  input : (ι → ℚ) → Prop

def Env.push {ι α : Type} (X : Env ι) (I : ι → Finset α) (tag : α → ℚ) : Env (Inside I) :=
  ⟨X.stage ∘ parent I,X.stream ∘ parent I,
    fun h => h = tag ∘ arg I ∨ ∃ f, X.input f ∧ h = f ∘ parent I⟩

inductive IndexOp : (ℕ → ℕ) → Prop
  | root : IndexOp Nat.sqrt
  | log : IndexOp Nat.log2

/-- Credit is an additive upper bound for word growth and elementary arithmetic
    steps. A scalar operation on words of at most w bits is charged polynomial
    bit cost. Repeated operations are charged for the full expansion. -/
inductive Run : {ι : Type} → Env ι → (ι → ℚ) → (ι → ℕ) → Prop where
  | literal {ι} (X : Env ι) (x : ℚ) :
      Run X (fun _ => x) (fun _ => size x+1)
  | read {ι} {X : Env ι} {f : ι → ℚ} {w : ι → ℕ} :
      X.input f → (∀ i, Fits (f i) (w i)) → Run X f (fun i => w i+1)
  | lift {ι α} {X : Env ι} {f : ι → ℚ} {w : ι → ℕ} (I : ι → Finset α) (tag : α → ℚ) :
      Run X f w → Run (X.push I tag) (f ∘ parent I) (w ∘ parent I)
  | widen {ι} {X : Env ι} {f : ι → ℚ} {u w : ι → ℕ} :
      Run X f u → (∀ i, u i ≤ w i) → Run X f w
  | unary {ι} {X : Env ι} {f : ι → ℚ} {w : ι → ℕ} {op : ℚ → ℚ} :
      Unary op → Run X f w → Run X (fun i => op (f i)) (fun i => w i+1)
  | binary {ι} {X : Env ι} {f g : ι → ℚ} {u w : ι → ℕ} {op : ℚ → ℚ → ℚ} :
      Binary op → Run X f u → Run X g w → Run X (fun i => op (f i) (g i)) (fun i => u i+w i+1)
  | branch {ι} {X : Env ι} {f g h k : ι → ℚ} {u v r s : ι → ℕ} :
      Run X f u → Run X g v → Run X h r → Run X k s →
      Run X (fun i => if f i ≤ g i then h i else k i) (fun i => u i+v i+r i+s i+1)
  | index {ι} {X : Env ι} {n u : ι → ℕ} {op : ℕ → ℕ} :
      IndexOp op → Run X (fun i => (n i:ℚ)) u →
      Run X (fun i => (op (n i):ℚ)) (fun i => u i+n i+1)
  | rationals {ι} {X : Env ι} {n u : ι → ℕ} :
      Run X (fun i => (n i:ℚ)) u →
      Run X (fun i => atIndex (n i)) (fun i => (u i+n i+4)^16)
  | digits {ι} {X : Env ι} {j n u w : ι → ℕ} (b : Bool) :
      Run X (fun i => (j i:ℚ)) u → Run X (fun i => (n i:ℚ)) w →
      Run X (fun i => (rank (strand (X.stream i) b (j i)) (n i):ℚ))
        (fun i => (u i+w i+j i+n i+4)^6)
  | power {ι} {X : Env ι} {f : ι → ℚ} {n u w : ι → ℕ} :
      Run X f u → Run X (fun i => (n i:ℚ)) w →
      Run X (fun i => f i ^ n i) (fun i => (u i+1)*(n i+1)+w i+1)
  | range {ι} {X : Env ι} {F : ι → ℕ → ℚ} {n u w : ι → ℕ} :
      Run X (fun i => (n i:ℚ)) u →
      (let I := fun i => Finset.range (n i)
       Run (X.push I Nat.cast) (fun z => F (parent I z) (arg I z)) (w ∘ parent I)) →
      Run X (fun i => ∑ j ∈ Finset.range (n i), F i j)
        (fun i => (n i+1)*(w i+1)+u i+1)
  | grid {ι} {X : Env ι} {F : ι → ℤ → ℚ} {m n u v w : ι → ℕ} :
      Run X (fun i => (m i:ℚ)) u → Run X (fun i => (n i:ℚ)) v →
      (let I := fun i => labels (m i) (n i)
       Run (X.push I Int.cast) (fun z => F (parent I z) (arg I z)) (w ∘ parent I)) →
      Run X (fun i => ∑ j ∈ labels (m i) (n i), F i j)
        (fun i => (2*m i*(n i+1)+2)*(w i+u i+v i+3))
  | minimize {ι} {X : Env ι} {F : ι → ℚ → ℚ} {m n u v w : ι → ℕ} :
      Run X (fun i => (m i:ℚ)) u → Run X (fun i => (n i:ℚ)) v →
      (let I := fun i => signals (m i) (n i)
       Run (X.push I id) (fun z => F (parent I z) (arg I z)) (w ∘ parent I)) →
      Run X (fun i => chooseSignal (m i) (n i) (F i))
        (fun i => (2*m i*(n i+1)+n i+3)*(w i+u i+v i+8))

def Fast {ι : Type} (X : Env ι) (f : ι → ℚ) := ∃ w, Run X f w ∧ Few X.stage w
def FastN {ι : Type} (X : Env ι) (n : ι → ℕ) :=
  Fast X (fun i => (n i:ℚ)) ∧ Few X.stage n
def FastZ {ι : Type} (X : Env ι) (j : ι → ℤ) := Fast X (fun i => (j i:ℚ))

end Wits.Gaussian.BitCost
