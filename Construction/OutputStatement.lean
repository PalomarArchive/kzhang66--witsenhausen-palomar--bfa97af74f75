/- The mathematical output of the v14 construction. PairStatement imports only
Mathlib. These definitions do not import the construction or its proofs. -/
module
public import PairStatement
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace PairStatement

def value (k σ : ℝ) : ℝ :=
  sInf {c | ∃ s h, admissible σ s h ∧ c = cost k σ s h}

inductive RationalStep : Law → Prop where
  | base (n : ℕ) (a : ℤ → ℚ) :
      RationalStep (fun x => if |x| ≤ n then (a ⌊x*((n:ℝ)+1)⌋ : ℝ) else 0)
  | update {f : Law} (h : RationalStep f) (x y : ℚ) :
      RationalStep (fun t => if t = x then (y:ℝ) else f t)

def rank (s : Stream) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * rank s n + (s n).toNat

def before (r t : Stream) := ∀ n, rank r n ≤ rank t n

structure Selection (v : ℝ) (F : Stream → ℝ) (seq : ℕ → Stream) (r : Stream) : Prop where
  monotone : ∀ n, before (seq n) (seq (n+1))
  stable : ∀ l, ∀ᶠ n in atTop, pad l (seq n) = pad l r
  minimizes : F r = v
  first : ∀ t, F t = v → before r t

structure ActionLimits (σ : ℝ) (s d : ℕ → Law) (t u : Law) : Prop where
  finite₁ : ∀ n, Integrable (fun x => ((s n x - x) - (t x - x))^2) (source σ)
  finite₂ : ∀ n, Integrable (fun w : ℝ × ℝ =>
    (d n (s n w.1 + w.2) - u (t w.1 + w.2))^2) ((source σ).prod (gaussianReal 0 1))
  first : Tendsto (fun n => ∫ x, ((s n x - x) - (t x - x))^2 ∂source σ)
    atTop (𝓝 0)
  second : Tendsto (fun n => ∫ w, (d n (s n w.1 + w.2) - u (t w.1 + w.2))^2
    ∂(source σ).prod (gaussianReal 0 1)) atTop (𝓝 0)

def stageFor (ε : ℝ) := ⌈Real.logb 2 (1/ε)⌉₊
structure Conclusion (k σ : ℝ) (s d : ℕ → ℝ → ℝ)
    (L U : ℕ → ℚ) (t u : ℝ → ℝ) : Prop where
  stage : ∀ n, RationalStep (s n) ∧ RationalStep (d n) ∧ PairStatement.admissible σ (s n) (d n) ∧
    (L n:ℝ) ≤ (value k σ) ∧ (value k σ) ≤ cost k σ (s n) (d n) ∧
    cost k σ (s n) (d n) ≤ (U n:ℝ) ∧ (U n:ℝ)-L n ≤ (1/2:ℝ)^(n+1)
  accuracy : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → let n := stageFor ε - 1
    cost k σ (s n) (d n) - (value k σ) ≤ ε
  rightAverage : ∀ x : ℝ, ∃ A : ℕ → ℝ,
    (∀ j, Tendsto (fun n => (2:ℝ)^j * (∫ z in x..x+(1/2:ℝ)^j, s n z-z)) atTop (𝓝 (A j))) ∧
    Tendsto A atTop (𝓝 (t x-x))
  receiver : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (u y))
  admissible : PairStatement.admissible σ t u
  optimal : cost k σ t u = (value k σ)
  global : ∀ v g, PairStatement.admissible σ v g → cost k σ t u ≤ cost k σ v g
  actions : ActionLimits σ s d t u
  signal : ∀ x, ContinuousAt t x ∨ (∃ a : ℚ, x = a) → Tendsto (fun n => s n x) atTop (𝓝 (t x))
  localUniform : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |d n y-u y| < ε
  costLimit : Tendsto (fun n => cost k σ (s n) (d n)) atTop (𝓝 (value k σ))

end PairStatement
end
