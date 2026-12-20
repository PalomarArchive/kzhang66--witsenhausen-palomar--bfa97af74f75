/- Exact equivalences for the statement of the published construction.
The all-pairs identity and the sequence use the same oracle output. -/
module
public import OutputStatement
public import PairBridge

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Registration
open Parameters Search AllPairs
set_option maxHeartbeats 2400000
set_option autoImplicit false

theorem feasible_compare (p : Parameters) (s h : PairStatement.Law) :
    PairStatement.admissible p.σ s h ↔ Admissible p.source s h := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · intro ha
    exact ⟨ha.sig,ha.recv,ha.effort,ha.est⟩

theorem value_compare (p : Parameters) : PairStatement.value p.k p.σ = p.optimum := by
  unfold PairStatement.value optimum Jstar
  congr 1
  ext c
  simp only [Set.mem_setOf_eq, feasible_compare p]
  <;> rfl

theorem grid_compare (s : PairStatement.Law) :
    Grid.RationalStep s ↔ PairStatement.RationalStep s := by
  constructor
  · intro h
    induction h with
    | base n a => exact .base n a
    | update _ x y ih => exact .update ih x y
  · intro h
    induction h with
    | base n a => exact .base n a
    | update _ x y ih => exact .update ih x y

theorem before_compare (s t : Bits) : Before s t ↔ PairStatement.before s t := by
  have h (r : Bits) (n : ℕ) : Search.rank r n = PairStatement.rank r n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Search.rank, PairStatement.rank, ih]
  simp only [Before, PairStatement.before, h]

theorem action_compare (p : Parameters) (s d : ℕ → PairStatement.Law)
    (t u : PairStatement.Law) :
    ActionLimits p s d t u ↔ PairStatement.ActionLimits p.σ s d t u :=
  ⟨fun h => ⟨h.finite₁,h.finite₂,h.first,h.second⟩,
    fun h => ⟨h.finite₁,h.finite₂,h.first,h.second⟩⟩

theorem conclusion_compare (p : Parameters) (s d : ℕ → PairStatement.Law)
    (L U : ℕ → ℚ) (t u : PairStatement.Law) :
    Conclusion p s d L U t u ↔ PairStatement.Conclusion p.k p.σ s d L U t u := by
  constructor
  · intro h
    refine ⟨?_,?_,h.rightAverage,h.receiver,(feasible_compare p t u).mpr h.admissible,
      ?_,fun v g a => h.global v g ((feasible_compare p v g).mp a),
      (action_compare p s d t u).mp h.actions,h.signal,h.localUniform,?_⟩
    · intro n
      rw [value_compare p, ← grid_compare, ← grid_compare, feasible_compare p]
      exact h.stage n
    · rw [value_compare p]
      exact h.accuracy
    · rw [value_compare p]
      exact h.optimal
    · rw [value_compare p]
      exact h.costLimit
  · intro h
    refine ⟨?_,?_,h.rightAverage,h.receiver,(feasible_compare p t u).mp h.admissible,
      ?_,fun v g a => h.global v g ((feasible_compare p v g).mpr a),
      (action_compare p s d t u).mpr h.actions,h.signal,h.localUniform,?_⟩
    · intro n
      rw [← value_compare p, grid_compare, grid_compare, ← feasible_compare p]
      exact h.stage n
    · rw [← value_compare p]
      exact h.accuracy
    · rw [← value_compare p]
      exact h.optimal
    · rw [← value_compare p]
      exact h.costLimit

theorem selection_compare (p : Parameters) (seq : ℕ → Bits) (r : Bits) :
    (Selection p seq r ∧ ∀ t, p.F t = p.optimum → Before r t) ↔
      PairStatement.Selection (PairStatement.value p.k p.σ) p.F seq r := by
  rw [value_compare p]
  constructor
  · rintro ⟨h,hl⟩
    exact ⟨fun n => (before_compare _ _).mp (h.monotone n),h.stable,h.minimizes,
      fun t ht => (before_compare _ _).mp (hl t ht)⟩
  · intro h
    exact ⟨⟨fun n => (before_compare _ _).mpr (h.monotone n),h.stable,h.minimizes⟩,
      fun t ht => (before_compare _ _).mpr (h.first t ht)⟩


/-- Display the same finite evaluations, convergence, selection and optimality
using the statement-side cost, admissibility, action limits and dyadic bounds. -/
def DisplayedOutput (p : Parameters) (a : Oracle.Plant) (m : Oracle.Matches a p) : Prop :=
  let w := Oracle.output m
  (∀ n x y, (Oracle.first a n x:ℝ) = w.U n x ∧ (Oracle.second a n y:ℝ) = w.d n y) ∧
  (∀ n s d, PairStatement.admissible p.σ s d →
    (Oracle.lo a n:ℝ) ≤ PairStatement.cost p.k p.σ s d) ∧
  (∀ n, (Machine.numbers n (Oracle.scores a n) (Oracle.choose a n)).Nonempty) ∧
  ∃ r, Tendsto (Oracle.choose a) atTop (𝓝 r) ∧
    PairStatement.Selection (PairStatement.value p.k p.σ) p.orderedModel.F (Oracle.choose a) r ∧
    PairStatement.Conclusion p.k p.σ w.U w.d (Oracle.lo a) (Oracle.hi a)
      (p.orderedModel.T r) (p.orderedModel.d r)

theorem display_iff (p : Parameters) (a : Oracle.Plant) (m : Oracle.Matches a p) :
    RealOutput p a m ↔ DisplayedOutput p a m := by
  constructor
  · rintro ⟨h1,h2,h3,r,hr,hsel,hfirst,hc⟩
    exact ⟨h1,fun n s d ha => h2 n s d ((feasible_compare p s d).mp ha),h3,r,hr,
      (selection_compare p.orderedModel _ _).mp ⟨hsel,hfirst⟩,
      (conclusion_compare p _ _ _ _ _ _).mp hc⟩
  rintro ⟨h1,h2,h3,r,hr,hsel,hc⟩
  have hs := (selection_compare p.orderedModel (Oracle.choose a) r).mpr hsel
  exact ⟨h1,fun n s d ha => h2 n s d ((feasible_compare p s d).mpr ha),h3,r,hr,hs.1,hs.2,
    (conclusion_compare p _ _ _ _ _ _).mpr hc⟩

/-- Registration bridge. The combined theorem keeps the published RealOutput
verbatim and identifies its displayed output on the very same stream. -/
theorem joint_displayed (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : NameOf f k) (hg : NameOf g σ) :
    let p : Parameters := ⟨k, σ, hk, hs, RationalOrder.states⟩
    let m := Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1))
      (shift_name hf) (shift_name hg)
    let e := (Oracle.output m).e
    RealOutput p _ m ∧ DisplayedOutput p _ m ∧
      minimizers p.orderedModel = PairStatement.surviving e.width e.score ∧
      PairStatement.optima k σ =
        (fun r => PairStatement.policy σ (p.orderedModel.T r) (p.orderedModel.d r)) ''
          PairStatement.surviving e.width e.score := by
  intro p m e
  obtain ⟨ho,hrest⟩ := joint_explicit k σ hk hs f g hf hg
  exact ⟨ho,(display_iff p _ m).mp ho,hrest⟩

#check @feasible_compare
#print axioms feasible_compare
#check @value_compare
#print axioms value_compare
#check @grid_compare
#print axioms grid_compare
#check @before_compare
#print axioms before_compare
#check @action_compare
#print axioms action_compare
#check @conclusion_compare
#print axioms conclusion_compare
#check @selection_compare
#print axioms selection_compare
#check @display_iff
#print axioms display_iff
#check @joint_displayed
#print axioms joint_displayed

end Wits.Gaussian.V14.Registration
end
