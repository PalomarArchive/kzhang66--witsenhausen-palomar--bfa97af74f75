/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleBudget

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {a : Plant} {p : Parameters}
def ready (a : Plant) (b n : ℕ) : Prop := b ≤ n ∧ costCap a (rad a (6*n)) < (2:ℚ)^n
instance (a : Plant) (b n : ℕ) : Decidable (ready a b n) := by unfold ready;infer_instance

theorem ready_late (a : Plant) (b : ℕ) : ∃ n, ready a b n := by
  obtain ⟨B,h⟩ := small_budget a
  exact ⟨max b B,le_max_left _ _,h _ (le_max_right _ _)⟩

def limit (a : Plant) (b : ℕ) := Nat.find (ready_late a b)
def stage (a : Plant) (b : ℕ) := 6*limit a b
def cover (a : Plant) (b : ℕ) := keep a (stage a b)

theorem stage_linear (a : Plant) :
    ∃ C : ℕ, ∀ b : ℕ, 1 ≤ b → b ≤ stage a b + 1 ∧ stage a b + 1 ≤ C*b := by
  obtain ⟨B,h⟩ := small_budget a
  refine ⟨6*(B+1)+1,?_⟩
  intro b hb
  have h1 : b ≤ limit a b := (Nat.find_spec (ready_late a b)).1
  have h2 : limit a b ≤ (B+1)*b := Nat.find_min' (ready_late a b)
    ⟨by nlinarith,h _ (by nlinarith)⟩
  unfold stage
  constructor <;> nlinarith

theorem coverage (h : Matches a p) (b : ℕ) : (output h).covers b (stage a b) := by
  let w := plan h.ordered
  let n := limit a b
  obtain ⟨hb,ht⟩ := Nat.find_spec (ready_late a b)
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_pow,Rat.cast_ofNat] at ht
  have hh : p.orderedModel.coverCoeff (w.m (6*n)) < (2:ℝ)^n :=
    (cost_cap h.ordered _).trans_lt ht
  apply (output h).accepted_cover
  exact (w.below_shift n).trans_lt ((w.rate hh).trans_le
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) _))

end Wits.Gaussian.Oracle
