/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PaperStages

@[expose] public section
/- One plan and one set of rational tables for the selection theorem,
   the all-minimizers equivalence, and finite covering. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Search.Machine
set_option maxHeartbeats 1500000
namespace Plan.Output
variable {p : Parameters} {a : p.Plan} (w : a.Output)
def scores (q : ℕ) (v : Word (w.e.width q)) : ℚ :=
  (w.rational q (bits v)).choose

theorem rational_input (q) : Scores w.e q (w.scores q) := fun v =>
  (w.rational q (bits v)).choose_spec.symm

theorem enumeration_size (q : ℕ) :
    (words (w.e.width q)).card = 2^(2*(a.N q)^2) := by rw [total_words,w.dims];rfl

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
  exact p.tests_iff w.e w.obj ha
theorem act_tendsto {T h : ℝ → ℝ} (ht : Admissible p.source T h)
    (hm : Tendsto (fun n => p.mse (w.U n) (w.d n) T h) atTop (𝓝 0)) :
    Tendsto (fun n => p.act (w.U n) (w.d n) T h) atTop (𝓝 0) := by
  have h := hm.sqrt
  rw [Real.sqrt_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => le_max_of_le_left (Real.sqrt_nonneg _)) (fun n => p.act_le (w.along.adm n) ht)


theorem cover (b : ℕ) :
    ∃ q ≥ b, (retained w.e q).Finite ∧
      ∀ T h, Admissible p.source T h → p.cost T h = p.optimum →
        ∃ r ∈ retained w.e q, p.act (w.S q r) (w.h q r) T h < (1/2:ℝ)^b :=
  p.action_cover w.obj w.approximation b

theorem description_count (q : ℕ) :
    (∑ j ∈ Finset.range (q+1), (words (w.e.width j)).card) ≤
      (2:ℕ)^((1+2*(100*a.A)^2)*(q+1)^2) := by
  simp only [total_words,w.dims]
  exact a.descriptions q
end Plan.Output

variable (p : Parameters)
theorem lemma_4_3_grid (hp : p.enumerates) :
    ∃ (a : p.Plan) (w : a.Output), rationalSquare w.e ∧
      p.ApproxTables w.e w.S w.h p.growthCap ∧
      p.Along w.e w.U w.d p.growthCap ∧
      (∀ q, a.N q ≤ 100*a.A*(q+1)) ∧
      (∀ q r, |w.e.scoreAt q r - p.F r| ≤ 18*tau q ∧
        p.cost (via w.e w.S q r) (via w.e w.h q r) ≤ w.e.scoreAt q r + 4*tau q) := by
  obtain ⟨a⟩ := p.plan_exists
  obtain ⟨w⟩ := a.implementation hp
  refine ⟨a,w,w.squares,w.approximation,w.along,fun q => (a.dimensions q).2,?_⟩
  intro q r
  obtain ⟨v,hv,he⟩ := w.eval q r
  rw [hv]
  exact ⟨he.score,he.cost⟩

theorem plan_guarantees {a : p.orderedModel.Plan} (w : a.Output) :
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

theorem theorem_4_1_grid :
    ∃ (a : p.orderedModel.Plan) (w : a.Output) (r : Bits),
      Tendsto (Machine.run w.scores) atTop (𝓝 r) ∧
      (∀ s, p.orderedModel.F s = p.optimum → Before r s) ∧
      p.Guarantees w.U w.d (fun q => Machine.lower q (w.scores q))
        (fun q => Machine.upper q (w.scores q)) (p.orderedModel.T r) (p.orderedModel.d r) := by
  obtain ⟨a⟩ := p.orderedModel.plan_exists
  obtain ⟨w⟩ := a.implementation p.exact_enumeration
  exact ⟨a,w,p.plan_guarantees w⟩
end Wits.Gaussian.Parameters
