/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
def fac : Nat := 15987200
def core (x : Nat) : Nat :=
  6*fac^3+3*x^2*fac-(6*x*fac^2+x^3)
def price (x : Nat) := 3989*10^9*(core (x^2))^32 / (50020*(6*fac^3)^32)
def mass (j v : Int) := price ((j+v).natAbs+2)
def allot (a b c d s : Nat) :=
  (min a b+min c d)*600^2+min (a-min a b) (c-min c d)*s^2
def perSide (j v : Int) (s : Nat) :=
  allot (mass j v) (mass j (v+600)) (mass j (600-v)) (mass j (1200-v)) s
def one (k i : Nat) :=
  let j : Int := 2*(k:Int)+1
  let v : Int := 2*(i:Int)+1
  let s := 600-4*(i+1)
  perSide j v s + perSide (-j) v s
def total (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total k i+one k i
def test (k : Nat) := decide (167754*5000000000000000000 < 1000000*162*total k 150)
def many (k : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (k+n) && many k n

end Wits.Gaussian.Second
