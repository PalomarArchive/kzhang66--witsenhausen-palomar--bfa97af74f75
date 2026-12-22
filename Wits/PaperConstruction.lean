/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Wits.RationalOrder
public import Wits.RandomSeeds
public import Wits.FiniteQueries

@[expose] public section
/- Combine the selection, performance and recovery conclusions at the
   exact enumeration of v8. Parameters.x indexes a coding of policies.
   It does not appear in the plant, admissibility, or the objective.
   The stage data are obtained existentially, by grid_stage_exists. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid
set_option maxHeartbeats 1600000

def stageFor (ε : ℝ) := ⌈Real.logb 2 (1/ε)⌉₊
theorem stage_tolerance {ε : ℝ} (he : 0 < ε) (hb : ε ≤ 1/2) :
    1 ≤ stageFor ε ∧ (1/2:ℝ)^(stageFor ε) ≤ ε := by
  have h : 1 < 1/ε := (one_lt_div he).mpr (by linarith)
  have hh : 0 < Real.logb 2 (1/ε) := Real.logb_pos (by norm_num) h
  refine ⟨Nat.ceil_pos.mpr hh,?_⟩
  rw [one_div_pow,one_div_le (by positivity) he]
  rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  exact Nat.le_ceil _

variable (p : Parameters)
def orderedModel : Parameters := {p with x := RationalOrder.states}
theorem exact_enumeration : p.orderedModel.enumerates :=
  ⟨RationalOrder.states_injective,RationalOrder.states_range⟩

def Guarantees (S h : ℕ → ℝ → ℝ) (L U : ℕ → ℚ) (T d : ℝ → ℝ) : Prop :=
  (∀ q, RationalStep (S q) ∧ RationalStep (h q) ∧ Admissible p.source (S q) (h q) ∧
    (L q:ℝ) ≤ p.optimum ∧ p.optimum ≤ p.cost (S q) (h q) ∧
    p.cost (S q) (h q) ≤ (U q:ℝ) ∧ (U q:ℝ)-L q ≤ (1/2:ℝ)^(q+1)) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → let n := stageFor ε - 1
    p.cost (S n) (h n) - p.optimum ≤ ε) ∧
  Admissible p.source T d ∧ p.cost T d = p.optimum ∧
  (∀ V g, Admissible p.source V g → p.cost T d ≤ p.cost V g) ∧
  Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum) ∧
  Tendsto (fun n => p.mse (S n) (h n) T d) atTop (𝓝 0) ∧
  Tendsto (fun n => p.act (S n) (h n) T d) atTop (𝓝 0) ∧
  (∀ x, ContinuousAt T x ∨ (∃ v : ℚ, x = v) → Tendsto (fun n => S n x) atTop (𝓝 (T x))) ∧
  (∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |h n y - d y| < ε) ∧
  (∀ y, Tendsto (fun n => h n y) atTop (𝓝 (d y))) ∧
  (∀ x : ℝ, ∃ A : ℕ → ℝ,
    (∀ j, Tendsto (fun q => (2:ℝ)^j * (∫ t in x..x+(1/2:ℝ)^j, S q t-t)) atTop (𝓝 (A j))) ∧
    Tendsto A atTop (𝓝 (T x-x)))

theorem output_guarantees (w : p.orderedModel.StageTables) :
    ∃ r, Tendsto (Machine.run w.scores) atTop (𝓝 r) ∧
      (∀ s, p.orderedModel.F s = p.optimum → Before r s) ∧
      p.Guarantees w.U w.d (fun q => Machine.lower q (w.scores q))
        (fun q => Machine.upper q (w.scores q)) (p.orderedModel.T r) (p.orderedModel.d r) := by
  obtain ⟨_,ht,r,hr,hl,ha,ho,hg,hx,hd,hy,hm,hw⟩ :=
    p.orderedModel.theorem_4_1_limits w.e w.obj w.along
  have he : Machine.run w.scores = w.e.seq := funext (Machine.identical_selection w.rational_input)
  rw [he]
  have hs (q) := w.finite_search_bounds q
  simp only [he] at hs
  refine ⟨r,hr,hl,?_,?_,ha,ho,hg,ht,hm,w.act_tendsto ha hm,?_,hd,hy,hw⟩
  · exact fun q => ⟨(w.finite q _).1,(w.finite q _).2,w.along.adm q,hs q⟩
  · intro ε hε hb n
    obtain ⟨hn,h0⟩ := stage_tolerance hε hb
    have hh : n+1 = stageFor ε := Nat.sub_add_cancel hn
    have h1 := hs n
    rw [← hh] at h0
    exact (sub_le_sub h1.2.2.1 h1.1).trans (h1.2.2.2.trans h0)
  intro x h
  apply hx
  rw [p.exact_enumeration.2]
  exact h.imp_right (by rintro ⟨a,rfl⟩; exact mem_range_self a)

theorem construction_all_parameters :
    ∃ (w : p.orderedModel.StageTables) (r : Bits),
      Tendsto (Machine.run w.scores) atTop (𝓝 r) ∧
      (∀ s, p.orderedModel.F s = p.optimum → Before r s) ∧
      p.Guarantees w.U w.d (fun q => Machine.lower q (w.scores q))
        (fun q => Machine.upper q (w.scores q)) (p.orderedModel.T r) (p.orderedModel.d r) := by
  obtain ⟨w⟩ := p.orderedModel.lemma_4_3_tables p.exact_enumeration
  exact ⟨w,p.output_guarantees w⟩
end Wits.Gaussian.Parameters
