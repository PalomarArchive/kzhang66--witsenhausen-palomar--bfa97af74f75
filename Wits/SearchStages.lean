/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PrefixMachine
public import Wits.PointInformation

@[expose] public section
/- Eqs. (4.7), (4.8), (4.10) and Corollary 4.4.
   The finite comparison program agrees with selection over all streams. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters.StageTables
open Search Search.Machine
variable {p : Parameters} (w : p.StageTables)
set_option maxHeartbeats 700000

def scores (q : ℕ) (v : Word (w.e.width q)) : ℚ :=
  (w.rational q (bits v)).choose

theorem rational_input (q) : Scores w.e q (w.scores q) := fun v =>
  (w.rational q (bits v)).choose_spec.symm

theorem enumeration_size (q : ℕ) :
    (words (w.e.width q)).card = 2^(2*(w.N q)^2) := by rw [total_words,w.width]

theorem all_survivors (q : ℕ) :
    bits '' (↑(survivors q (w.scores q)) : Set (Word (w.e.width q))) = retained w.e q := by
  ext s
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨trunc_bits v,(survives_iff (w.rational_input q) v).mp hv⟩
  intro h
  have ht := (bits_take _ s).trans h.1
  refine ⟨_,(survives_iff (w.rational_input q) _).mpr ?_,ht⟩
  rw [ht]
  exact h.2

theorem selected_prefix (q : ℕ) :
    (numbers q (w.scores q) (Machine.run w.scores q)).Nonempty ∧
    Machine.run w.scores (q+1) = w.e.seq (q+1) ∧
    w.S q (Machine.run w.scores (q+1)) = w.U q ∧ w.h q (Machine.run w.scores (q+1)) = w.d q := by
  rw [identical_selection w.rational_input,identical_selection w.rational_input]
  exact ⟨(valid_step (w.rational_input q) (w.e.run q).property).1,rfl,rfl,rfl⟩

theorem rational_endpoints (q : ℕ) :
    (Machine.lower q (w.scores q):ℝ) = w.e.z q-η q/2 ∧
    (Machine.upper q (w.scores q):ℝ) = w.e.z q+7*η q/2 := by
  unfold Machine.lower Machine.upper
  push_cast
  rw [z_eq (w.rational_input q),delta_eq]
  exact ⟨rfl,rfl⟩

theorem finite_search_bounds (q : ℕ) :
    let r := Machine.run w.scores (q+1)
    let L := Machine.lower q (w.scores q)
    let U := Machine.upper q (w.scores q)
    (L:ℝ) ≤ p.optimum ∧ p.optimum ≤ p.cost (w.S q r) (w.h q r) ∧
      p.cost (w.S q r) (w.h q r) ≤ (U:ℝ) ∧ (U:ℝ)-L ≤ (1/2:ℝ)^(q+1) := by
  dsimp only
  rw [(w.rational_endpoints q).1,(w.rational_endpoints q).2,
    (w.selected_prefix q).2.2.1,(w.selected_prefix q).2.2.2]
  exact (p.theorem_4_1_limits w.e w.obj w.along).1 q

theorem finite_iff (T h : ℝ → ℝ) (ha : Admissible p.source T h) :
    p.cost T h = p.optimum ↔
      ∃ r, same p.source T h (p.T r) (p.d r) ∧
        ∀ q, take (w.e.width q) r ∈ survivors q (w.scores q) := by
  have eq (q) (r : Bits) : take (w.e.width q) r ∈ survivors q (w.scores q) ↔ w.e.pass q r := by
    rw [survives_iff (w.rational_input q),bits_take]
    unfold Data.pass Data.scoreAt
    rw [trunc_twice _ le_rfl]
  simp only [eq]
  exact w.pass_exact T h ha
end Wits.Gaussian.Parameters.StageTables

namespace Wits.Gaussian.Parameters
open Search Search.Machine
variable (p : Parameters)

theorem corollary_4_4_program (he : p.enumerates) :
    ∃ (width : ℕ → ℕ) (f : ∀ q, Word (width q) → ℚ),
      ∀ T h, Admissible p.source T h → (p.cost T h = p.optimum ↔
        ∃ r, same p.source T h (p.T r) (p.d r) ∧
          ∀ q, take (width q) r ∈ survivors q (f q)) := by
  obtain ⟨w⟩ := p.lemma_4_3_tables he
  exact ⟨w.e.width,w.scores,w.finite_iff⟩
end Wits.Gaussian.Parameters
