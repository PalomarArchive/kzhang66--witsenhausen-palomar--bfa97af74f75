/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleFunctions

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

abbrev Raw := ℚ → ℚ
structure Valid (a : Raw) (x : ℝ) : Prop where
  ok : ∀ {ε : ℚ}, 0 < ε → |(a ε:ℝ)-x| ≤ ε
def safe (a : Raw) : Prop := ∃ x : ℝ, Valid a x ∧ 0 < x

def fromDyadic (f : ℕ → ℚ) : Raw := fun ε => f (depth ε)
def lit (x : ℚ) : Raw := fun _ => x
def neg (a : Raw) : Raw := fun ε => -a ε
def plus (a b : Raw) : Raw := fun ε => a (ε/2)+b (ε/2)
def larger (a b : Raw) : Raw := fun ε => max (a ε) (b ε)
def smaller (a b : Raw) : Raw := fun ε => min (a ε) (b ε)
def mag (a : Raw) : Raw := fun ε => |a ε|
def size (a : Raw) := |a 1|+1
def prod (a b : Raw) : Raw := fun ε =>
  let δ := min 1 (ε/(size a+size b+1))
  a δ * b δ
def decay (a : Raw) : Raw := fun ε => expQ (max 0 (a (ε/2))) (ε/2)
def guardAt (a : Raw) (n : ℕ) := a ((1/2:ℚ)^n)-(1/2:ℚ)^n
theorem guards {a : Raw} (h : safe a) : ∃ n, 0 < guardAt a n := by
  obtain ⟨x,hx,h⟩ := h
  exact (Name.mk a hx.ok).exists_pos h

def base (a : Raw) (h : safe a) := guardAt a (Nat.find (guards h))
def inverse (a : Raw) (h : safe a) : Raw := fun ε =>
  (max (base a h) (a (ε*(base a h)^2)))⁻¹
def div (a b : Raw) (h : safe b) := prod a (inverse b h)

variable {a b : Raw} {x y : ℝ}
theorem readBits (f : ℕ → ℚ) (h : ∀ n, |(f n:ℝ)-x| ≤ (1/2:ℝ)^n) :
    Valid (fromDyadic f) x := ⟨(supply f h).ok⟩
theorem const_ok (r : ℚ) : Valid (lit r) (r:ℝ) := ⟨(Name.fixed r).ok⟩
theorem two : Valid (lit 2) 2 := ⟨Name.two.ok⟩
theorem four : Valid (lit 4) 4 := ⟨Name.four.ok⟩
theorem unity : Valid (lit 1) 1 := ⟨Name.one.ok⟩
theorem size_pos (a : Raw) : 0 < size a := by unfold size;positivity
theorem base_pos (a : Raw) (h : safe a) : 0 < base a h := Nat.find_spec (guards h)

namespace Valid
theorem negated (h : Valid a x) : Valid (neg a) (-x) := ⟨(Name.mk a h.ok).minus.ok⟩
theorem bound (h : Valid a x) : |x| ≤ (size a:ℝ) := (Name.mk a h.ok).capped
theorem floor (h : Valid a x) (ha : safe a) : (base a ha:ℝ) ≤ x :=
  (Name.mk a h.ok).lowerAt_le _
theorem add (h : Valid a x) (g : Valid b y) : Valid (plus a b) (x+y) :=
  ⟨((Name.mk a h.ok).plus (Name.mk b g.ok)).ok⟩
theorem high (h : Valid a x) (g : Valid b y) : Valid (larger a b) (max x y) :=
  ⟨((Name.mk a h.ok).high (Name.mk b g.ok)).ok⟩
theorem low (h : Valid a x) (g : Valid b y) : Valid (smaller a b) (min x y) :=
  ⟨((Name.mk a h.ok).low (Name.mk b g.ok)).ok⟩
theorem absolute (h : Valid a x) : Valid (mag a) |x| := ⟨(Name.mk a h.ok).magnitude.ok⟩
theorem mul (h : Valid a x) (g : Valid b y) : Valid (prod a b) (x*y) :=
  ⟨((Name.mk a h.ok).times (Name.mk b g.ok)).ok⟩
theorem square (h : Valid a x) : Valid (prod a a) (x^2) := by rw [pow_two];exact h.mul h
theorem small (h : Valid a x) (hx : 0 ≤ x) : Valid (decay a) (Real.exp (-x)) :=
  ⟨((Name.mk a h.ok).smallExp hx).ok⟩
theorem safe_of (h : Valid a x) (hx : 0 < x) : safe a := ⟨x,h,hx⟩
theorem inv (h : Valid a x) (ha : safe a) : Valid (inverse a ha) x⁻¹ :=
  ⟨((Name.mk a h.ok).invert (lt_of_lt_of_le (by exact_mod_cast base_pos a ha) (h.floor ha))).ok⟩
theorem quotient (h : Valid a x) (g : Valid b y) (hb : safe b) : Valid (div a b hb) (x/y) := by
  rw [div_eq_mul_inv];exact h.mul (g.inv hb)
end Valid

structure Plant where
  k : Raw
  s : Raw
  hk : safe k
  hs : safe s

structure Matches (a : Plant) (p : Parameters) : Prop where
  k : Valid a.k p.k
  s : Valid a.s p.σ

def plant (f g : ℕ → ℚ) (hf : safe (fromDyadic f)) (hg : safe (fromDyadic g)) : Plant :=
  ⟨fromDyadic f,fromDyadic g,hf,hg⟩

theorem entered (p : Parameters) (f g : ℕ → ℚ)
    (hf : ∀ n, |(f n:ℝ)-p.k| ≤ (1/2:ℝ)^n)
    (hg : ∀ n, |(g n:ℝ)-p.σ| ≤ (1/2:ℝ)^n) :
    Matches (plant f g ((readBits f hf).safe_of p.hk) ((readBits g hg).safe_of p.hs)) p :=
  ⟨readBits f hf,readBits g hg⟩

end Wits.Gaussian.Oracle
