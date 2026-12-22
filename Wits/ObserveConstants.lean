/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveNumber

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

namespace Expr
def b := add (mul (num 2) sig) (divk (num 2))
def reachE := add (num 8) (divk (mul (num 4) (add (num 2) b)))
def height := add (num 8) (mul (num 8) sig)
def capE := add (num 12) (mul (num 8) (power b 2))
def maxE := add (num 1) (mul capE (add (num 6) (mul (num 4) (power b 2))))
def localE := mul (add (num 25) (mul (num 128) (power height 4))) (mul (num 2) height)
def decayE := mul peak (mul (exponential (add (mul (num 2) (power sig 2)) (num 2)))
    (num (Nat.factorial 15)))
def coeffE := add (add (divK (num 64)) (num 3)) (div2K localE)
def priceE := add (add (num 4) (mul (num 2) coeffE))
    (mul (num 4) (mul (mul localE decayE) (mul (num 2) height)))
def factorE := mul (mul (mul (num 4) (power priceE 2)) (add maxE (num 1))) capE
def ampE := add (num 1) (mul (num 4)
    (mul (num 4) (exponential (mul (num 2) (power (half b) 2)))))
def tailE := mul (num 4) (add (mul (add (num 1) (mul (num 2) (power reachE 2)))
    (mul (num 2) (add (mul (num 4) (power sig 2)) (num 1)))) (num 10))
def rawE := add (add (add (num 1) (mul (num 4) (divK (num 8))))
    (mul (num 4) ampE)) (mul (num 2) tailE)
def costE := mul factorE rawE

theorem as_reach (p : Parameters) : reachE.value p = reach p := by
  simp only [reachE,b,value,Nat.cast_ofNat];rfl
theorem as_price (p : Parameters) : priceE.value p = price p := by
  simp only [priceE,coeffE,localE,decayE,height,value,Nat.cast_ofNat];rfl
theorem as_factor (p : Parameters) : factorE.value p = factor p := by
  simp only [factorE,value,as_price,maxE,capE,b,Nat.cast_ofNat,Nat.cast_one];rfl
theorem as_total (p : Parameters) : costE.value p = costC p := by
  simp only [costE,value,as_factor,rawE,tailE,as_reach,ampE,b,Nat.cast_ofNat,Nat.cast_one];rfl
end Expr

structure Sizes where
  offset : ℕ
  span : ℕ
  growth : ℕ
def controls (u : Oracle.Plant) : Sizes :=
  ⟨Nat.log2 (Expr.costE.eval u)+1,16*(Expr.sig.eval u + 1),2*(Expr.reachE.eval u + 1)⟩
structure Good (p : Parameters) (s : Sizes) : Prop where
  bound : costC p ≤ (2:ℝ)^s.offset
  span : 16*p.σ ≤ s.span
  span_min : (16:ℝ) ≤ s.span
  growth : 2*reach p ≤ s.growth

theorem controls_ok {p : Parameters} {u : Oracle.Plant} (h : Oracle.Matches u p) :
    Good p (controls u) := by
  have h1 := (expr_bound h Expr.costE).2
  have h2 := (expr_bound h Expr.reachE).2
  rw [Expr.as_total] at h1
  rw [Expr.as_reach] at h2
  have h3 : p.σ ≤ (Expr.sig.eval u:ℝ) := (expr_bound h Expr.sig).2
  constructor
  · apply h1.trans
    exact_mod_cast (Nat.lt_log2_self (n := Expr.costE.eval u)).le
  all_goals
    simp only [controls,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith [p.hs]

end Wits.Gaussian.Observe
