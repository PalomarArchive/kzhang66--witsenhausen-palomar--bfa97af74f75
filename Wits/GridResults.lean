/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridStages

@[expose] public section
/- The mathematical clauses of 4.1, 4.3, 4.4, 4.5 for rational tables.
   No extra assumption about the evaluation error, cost, or action approximation.
   The construction here is existential. It does not bound the number
   of bits of the selected grid or verify the complexity in Appendix C. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Grid Search
set_option maxHeartbeats 1700000
variable (p : Parameters)

def enumerates : Prop := Function.Injective p.x ∧ range p.x = range (Rat.cast : ℚ → ℝ)
theorem rational_list (ha : p.enumerates) : p.rationalStates := by
  intro i
  have h : p.x i ∈ range (Rat.cast : ℚ → ℝ) := ha.2 ▸ (mem_range_self i : p.x i ∈ range p.x)
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv.symm⟩

theorem lemma_4_3_tables (ha : p.enumerates) : Nonempty p.StageTables :=
  p.grid_stage_exists (p.rational_list ha) ha.1

namespace StageTables
variable {p} (w : p.StageTables)

theorem score_rat (q : ℕ) : ∃ z : ℚ, w.e.z q = z := w.rational q _

theorem rational_stage (q : ℕ) :
    RationalStep (w.U q) ∧ RationalStep (w.d q) ∧
    Admissible p.source (w.U q) (w.d q) ∧
    ∃ L U : ℚ, (L:ℝ) = w.e.z q-η q/2 ∧ (U:ℝ) = w.e.z q+7*η q/2 ∧
      (L:ℝ) ≤ p.optimum ∧ p.optimum ≤ p.cost (w.U q) (w.d q) ∧
      p.cost (w.U q) (w.d q) ≤ (U:ℝ) ∧ (U:ℝ)-(L:ℝ) ≤ (1/2:ℝ)^(q+1) := by
  obtain ⟨z,hz⟩ := w.score_rat q
  have hh := (p.theorem_4_1_limits w.e w.obj w.along).1 q
  dsimp only at hh
  refine ⟨(w.finite q _).1,(w.finite q _).2,w.along.adm q,
    z-(1/2:ℚ)^(q+4)/2,z+7*(1/2:ℚ)^(q+4)/2,?_⟩
  rw [hz,η] at hh ⊢
  push_cast
  exact ⟨rfl,rfl,hh⟩

theorem cover_now (q : ℕ) :
    (retained w.e q).Finite ∧
    ∀ T h, Admissible p.source T h → p.cost T h = p.optimum →
      ∃ r ∈ retained w.e q, RationalStep (w.S q r) ∧ RationalStep (w.h q r) ∧
        Admissible p.source (w.S q r) (w.h q r) ∧
        p.cost (w.S q r) (w.h q r) ≤ p.optimum + 4*η q ∧
        p.act (w.S q r) (w.h q r) T h < (1/2:ℝ)^(q+1) := by
  refine ⟨retained_finite _ _,?_⟩
  intro T h ht ho
  obtain ⟨s,he,hp⟩ := (p.tests_iff w.e w.obj ht).mp ho
  let r := trunc (w.e.width q) s
  refine ⟨r,retained_trunc w.e (hp q),(w.finite q r).1,(w.finite q r).2,w.adm q s,?_,?_⟩
  · have h1 := w.cost q s
    have h2 := (p.score_bounds w.e w.obj q).1
    have h3 : w.e.scoreAt q s ≤ w.e.z q+3*η q := hp q
    exact h1.trans (by linarith)
  · apply lt_of_le_of_lt (p.act_le (w.adm q s) ht)
    rw [p.mse_same he]
    exact (Real.sqrt_lt' (by positivity)).mpr (w.error q s)

theorem pass_exact (T h : ℝ → ℝ) (ha : Admissible p.source T h) :
    p.cost T h = p.optimum ↔
    ∃ r, same p.source T h (p.T r) (p.d r) ∧ ∀ q, w.e.pass q r :=
  p.tests_iff w.e w.obj ha

theorem act_tendsto {T h : ℝ → ℝ} (ht : Admissible p.source T h)
    (hm : Tendsto (fun n => p.mse (w.U n) (w.d n) T h) atTop (𝓝 0)) :
    Tendsto (fun n => p.act (w.U n) (w.d n) T h) atTop (𝓝 0) := by
  have h := hm.sqrt
  rw [Real.sqrt_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => le_max_of_le_left (Real.sqrt_nonneg _)) (fun n => p.act_le (w.along.adm n) ht)

end StageTables

theorem theorem_4_1_rational (ha : p.enumerates) :
    ∃ w : p.StageTables,
    (∀ q, RationalStep (w.U q) ∧ RationalStep (w.d q) ∧
      Admissible p.source (w.U q) (w.d q) ∧
      ∃ L U : ℚ, (L:ℝ) = w.e.z q-η q/2 ∧ (U:ℝ) = w.e.z q+7*η q/2 ∧
        (L:ℝ) ≤ p.optimum ∧ p.optimum ≤ p.cost (w.U q) (w.d q) ∧
        p.cost (w.U q) (w.d q) ≤ (U:ℝ) ∧ (U:ℝ)-(L:ℝ) ≤ (1/2:ℝ)^(q+1)) ∧
    Tendsto (fun n => p.cost (w.U n) (w.d n)) atTop (𝓝 p.optimum) ∧
    ∃ r, Tendsto w.e.seq atTop (𝓝 r) ∧ (∀ s, p.F s = p.optimum → Before r s) ∧
      Admissible p.source (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) = p.optimum ∧
      (∀ U d, Admissible p.source U d → p.cost (p.T r) (p.d r) ≤ p.cost U d) ∧
      (∀ x, ContinuousAt (p.T r) x ∨ (∃ a : ℚ, x = a) →
        Tendsto (fun n => w.U n x) atTop (𝓝 (p.T r x))) ∧
      (∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |w.d n y - p.d r y| < ε) ∧
      (∀ y, Tendsto (fun n => w.d n y) atTop (𝓝 (p.d r y))) ∧
      Tendsto (fun n => p.act (w.U n) (w.d n) (p.T r) (p.d r)) atTop (𝓝 0) ∧
      p.recovery w.U r := by
  obtain ⟨w⟩ := p.lemma_4_3_tables ha
  obtain ⟨_,ht,r,hr,hl,had,ho,hg,hx,hd,hy,hm,hrec⟩ := p.theorem_4_1_limits w.e w.obj w.along
  refine ⟨w,w.rational_stage,ht,r,hr,hl,had,ho,hg,?_,hd,hy,w.act_tendsto had hm,hrec⟩
  intro x he
  apply hx
  rw [ha.2]
  exact he.imp_right (by rintro ⟨a,rfl⟩; exact mem_range_self a)

theorem theorem_4_5_rational (ha : p.enumerates) :
    ∃ w : p.StageTables, ∀ q, (retained w.e q).Finite ∧
      ∀ T h, Admissible p.source T h → p.cost T h = p.optimum →
        ∃ r ∈ retained w.e q, RationalStep (w.S q r) ∧ RationalStep (w.h q r) ∧
          Admissible p.source (w.S q r) (w.h q r) ∧
          p.cost (w.S q r) (w.h q r) ≤ p.optimum + 4*η q ∧
          p.act (w.S q r) (w.h q r) T h < (1/2:ℝ)^(q+1) := by
  obtain ⟨w⟩ := p.lemma_4_3_tables ha
  exact ⟨w,w.cover_now⟩
end Wits.Gaussian.Parameters
