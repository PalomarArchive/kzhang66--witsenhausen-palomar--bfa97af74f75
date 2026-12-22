/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitPad
public import Wits.BitCover

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000

/-- A block of signed integer operations on fractions of width b. We charge
    a fourth power for schoolbook arithmetic, allowing scratch space, long
    division, reductions and control. Each summation and search recharges the
    body for every input. Constants in the tariffs do not depend on the stage. -/
def block (b : ℕ) := 32768*(b+8)^4
def tariff (b : ℕ) := b*block b

/-- The two indices after the value are a width envelope and a bit budget.
    The rationals instruction allows a box scan with duplicate removal,
    comparisons, and denominator reduction. The digits instruction charges
    for the pairing indices as well as reading and accumulating all digits. -/
inductive Bill : {ι : Type} → Env ι → (ι → ℚ) → (ι → ℕ) → (ι → ℕ) → Prop where
  | literal {ι} (X : Env ι) (x : ℚ) :
      Bill X (fun _ => x) (fun _ => size x+1) (fun _ => block (size x+1))
  | read {ι} {X : Env ι} {f : ι → ℚ} {w : ι → ℕ} :
      X.input f → (∀ i, Fits (f i) (w i)) → Bill X f (fun i => w i+1) (fun i => block (w i+1))
  | lift {ι α} {X : Env ι} {f : ι → ℚ} {w p : ι → ℕ} (I : ι → Finset α) (tag : α → ℚ) :
      Bill X f w p → Bill (X.push I tag) (f ∘ parent I) (w ∘ parent I) (p ∘ parent I)
  | widen {ι} {X : Env ι} {f : ι → ℚ} {u w p r : ι → ℕ} :
      Bill X f u p → (∀ i, u i ≤ w i) → (∀ i, p i ≤ r i) → Bill X f w r
  | unary {ι} {X : Env ι} {f : ι → ℚ} {w p : ι → ℕ} {op : ℚ → ℚ} :
      Unary op → Bill X f w p → Bill X (fun i => op (f i)) (fun i => w i+1)
        (fun i => p i+block (w i+1))
  | binary {ι} {X : Env ι} {f g : ι → ℚ} {u w p r : ι → ℕ} {op : ℚ → ℚ → ℚ} :
      Binary op → Bill X f u p → Bill X g w r → Bill X (fun i => op (f i) (g i)) (fun i => u i+w i+1)
        (fun i => p i+r i+block (u i+w i+1))
  | branch {ι} {X : Env ι} {f g h k : ι → ℚ} {u v r s p a b d : ι → ℕ} :
      Bill X f u p → Bill X g v a → Bill X h r b → Bill X k s d →
      Bill X (fun i => if f i ≤ g i then h i else k i) (fun i => u i+v i+r i+s i+1)
        (fun i => p i+a i+b i+d i+block (u i+v i+r i+s i+1))
  | index {ι} {X : Env ι} {n u p : ι → ℕ} {op : ℕ → ℕ} :
      IndexOp op → Bill X (fun i => (n i:ℚ)) u p →
      Bill X (fun i => (op (n i):ℚ)) (fun i => u i+n i+1)
        (fun i => p i+(n i+1)*block (u i+n i+1))
  | rationals {ι} {X : Env ι} {n u p : ι → ℕ} :
      Bill X (fun i => (n i:ℚ)) u p →
      Bill X (fun i => atIndex (n i)) (fun i => (u i+n i+4)^16)
        (fun i => p i+(n i+3)^12*block ((u i+n i+4)^16))
  | digits {ι} {X : Env ι} {j n u w p r : ι → ℕ} (b : Bool) :
      Bill X (fun i => (j i:ℚ)) u p → Bill X (fun i => (n i:ℚ)) w r →
      Bill X (fun i => (rank (strand (X.stream i) b (j i)) (n i):ℚ))
        (fun i => (u i+w i+j i+n i+4)^6)
        (fun i => p i+r i+(j i+n i+3)^4*block ((u i+w i+j i+n i+4)^6))
  | power {ι} {X : Env ι} {f : ι → ℚ} {n u w p r : ι → ℕ} :
      Bill X f u p → Bill X (fun i => (n i:ℚ)) w r →
      Bill X (fun i => f i ^ n i) (fun i => (u i+1)*(n i+1)+w i+1)
        (fun i => p i+r i+(n i+1)*block ((u i+1)*(n i+1)+w i+1))
  | range {ι} {X : Env ι} {F : ι → ℕ → ℚ} {n u w p r : ι → ℕ} :
      Bill X (fun i => (n i:ℚ)) u p →
      (let I := fun i => Finset.range (n i)
       Bill (X.push I Nat.cast) (fun z => F (parent I z) (arg I z)) (w ∘ parent I) (r ∘ parent I)) →
      Bill X (fun i => ∑ j ∈ Finset.range (n i), F i j)
        (fun i => (n i+1)*(w i+1)+u i+1)
        (fun i => p i+n i*r i+(n i+1)*block ((n i+1)*(w i+1)+u i+1))
  | grid {ι} {X : Env ι} {F : ι → ℤ → ℚ} {m n u v w p a r : ι → ℕ} :
      Bill X (fun i => (m i:ℚ)) u p → Bill X (fun i => (n i:ℚ)) v a →
      (let I := fun i => labels (m i) (n i)
       Bill (X.push I Int.cast) (fun z => F (parent I z) (arg I z)) (w ∘ parent I) (r ∘ parent I)) →
      Bill X (fun i => ∑ j ∈ labels (m i) (n i), F i j)
        (fun i => (2*m i*(n i+1)+2)*(w i+u i+v i+3))
        (fun i => p i+a i+(2*m i*(n i+1))*r i+(2*m i*(n i+1)+1)*block ((2*m i*(n i+1)+2)*(w i+u i+v i+3)))
  | minimize {ι} {X : Env ι} {F : ι → ℚ → ℚ} {m n u v w p a r : ι → ℕ} :
      Bill X (fun i => (m i:ℚ)) u p → Bill X (fun i => (n i:ℚ)) v a →
      (let I := fun i => signals (m i) (n i)
       Bill (X.push I id) (fun z => F (parent I z) (arg I z)) (w ∘ parent I) (r ∘ parent I)) →
      Bill X (fun i => chooseSignal (m i) (n i) (F i))
        (fun i => (2*m i*(n i+1)+n i+3)*(w i+u i+v i+8))
        (fun i => p i+a i+(2*m i*(n i+1)+1)*r i+(2*m i*(n i+1)+2)*block ((2*m i*(n i+1)+n i+3)*(w i+u i+v i+8)))

end Wits.Gaussian.BitCost
