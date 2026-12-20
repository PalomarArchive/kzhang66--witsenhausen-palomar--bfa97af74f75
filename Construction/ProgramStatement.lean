/- Mathematical interface to the existing v14 oracle algorithm.
The width, rational evaluations and order rule refer to the same tables
as the description of all optimal policy classes. -/
module
public import OutputStatement

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace PairStatement
set_option autoImplicit false

def names (f : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → |(f n:ℝ) - x| ≤ (1/2:ℝ)^n

structure Record where
  dims : ℕ → ℕ
  score : ℕ → Stream → ℝ
  objective : Stream → ℝ
  seq : ℕ → Stream
  first : ℕ → ℚ → ℚ
  second : ℕ → ℚ → ℚ
  signal : ℕ → Law
  receiver : ℕ → Law
  lower : ℕ → ℚ
  upper : ℕ → ℚ
  T : Stream → Law
  d : Stream → Law

namespace Record
variable (w : Record)
def width (n : ℕ) := 2 * (w.dims n)^2
def atPrefix (n : ℕ) (s : Stream) : ℝ := w.score n (pad (w.width n) s)
def eligible (n : ℕ) (s : Stream) : Prop :=
  pad (w.width n) s = s ∧
  (∀ t, w.atPrefix n s ≤ w.atPrefix n t + 3*(1/2:ℝ)^(n+4)) ∧
  before (w.seq n) s

/-- All numerical scores are rational on the finite prefix set. The next
prefix is the least eligible prefix in the nondecreasing order rule.
No prior bits are required to stay fixed until their stabilization time. -/
structure Scan : Prop where
  growth : StrictMono w.dims
  linear : ∃ C : ℕ, ∀ n, w.dims n ≤ C*(n+1)
  rational : ∀ n s, ∃ z : ℚ, (z:ℝ) = w.atPrefix n s
  uniform : ∀ n s, |w.atPrefix n s - w.objective s| ≤ (1/2:ℝ)^(n+4)/2
  zero : w.seq 0 = fun _ => false
  pick : ∀ n, w.eligible n (w.seq (n+1)) ∧ ∀ t, w.eligible n t → before (w.seq (n+1)) t
  endpoints : ∀ n, ∃ s, (∀ t, w.atPrefix n s ≤ w.atPrefix n t) ∧
    (w.lower n:ℝ) = w.atPrefix n s - (1/2:ℝ)^(n+4)/2 ∧
    (w.upper n:ℝ) = w.atPrefix n s + 7*(1/2:ℝ)^(n+4)/2

def output (k σ : ℝ) : Prop :=
  (∀ n x y, (w.first n x:ℝ) = w.signal n x ∧ (w.second n y:ℝ) = w.receiver n y) ∧
  (∀ n s d, admissible σ s d → (w.lower n:ℝ) ≤ cost k σ s d) ∧
  (∀ n, ∃ t, w.eligible n t) ∧
  ∃ r, Tendsto w.seq atTop (𝓝 r) ∧ Selection (value k σ) w.objective w.seq r ∧
    Conclusion k σ w.signal w.receiver w.lower w.upper (w.T r) (w.d r)

def joint (k σ : ℝ) : Prop :=
  w.Scan ∧ w.output k σ ∧
  {s | ∀ t, w.objective s ≤ w.objective t} = surviving w.width w.score ∧
  optima k σ = (fun s => policy σ (w.T s) (w.d s)) '' surviving w.width w.score
end Record
end PairStatement
end
