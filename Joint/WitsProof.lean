/- Joint statement comparison for the existing v14 construction. -/
module
public import JointClaim
public import ConstructionPair

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Registration
open Parameters Search AllPairs
set_option maxHeartbeats 1800000

private theorem feasible_iff (p : Parameters) (s h : PairStatement.Law) :
    PairStatement.admissible p.σ s h ↔ Admissible p.source s h := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · intro ha
    exact ⟨ha.sig,ha.recv,ha.effort,ha.est⟩

/-- Minimization over all feasible competitors is equivalent to attaining
the infimum, including the same almost-everywhere convention on each law. -/
theorem classes_eq (p : Parameters) :
    PairStatement.optima p.k p.σ = AllPairs.optima p := by
  ext c
  constructor
  · rintro ⟨s,h,ha,hmin,he⟩
    have hs := (feasible_iff p s h).mp ha
    refine ⟨s,h,hs,le_antisymm ?_ (cost_lower p.Kpos hs),he⟩
    apply le_csInf
    · exact ⟨_,s,h,hs,rfl⟩
    · rintro _ ⟨a,b,hab,rfl⟩
      exact hmin a b ((feasible_iff p a b).mpr hab)
  · rintro ⟨s,h,ha,ho,he⟩
    refine ⟨s,h,(feasible_iff p s h).mpr ha,?_,he⟩
    intro a b hab
    exact ho.le.trans (cost_lower p.Kpos ((feasible_iff p a b).mp hab))

/-- The finite tests can be written without choosing a minimizer of the score. -/
theorem tests_eq (e : Data) :
    PairStatement.surviving e.width e.score = AllPairs.survivors e := by
  ext r
  change (∀ n t, e.scoreAt n r ≤ e.scoreAt n t + 3 * η n) ↔ _
  simp only [survivors, Set.mem_iInter, Set.mem_iUnion, cylinder, Set.mem_ofPred_eq]
  constructor
  · intro h n
    exact ⟨_,retained_trunc e (h n (e.min_score n).choose),rfl⟩
  · intro h n t
    obtain ⟨π,hπ,hr⟩ := h n
    have hp := hπ.2
    unfold Data.pass Data.scoreAt at hp
    rw [hπ.1] at hp
    have bound : e.scoreAt n r ≤ e.z n + 3 * η n := by
      unfold Data.scoreAt
      rw [hr]
      exact hp
    exact bound.trans (add_le_add_left ((e.min_score n).choose_spec t) _)

/-- The same sequence used in Theorem 3.1 gives exactly the optimal classes
when all streams surviving every finite test are decoded. -/
theorem joint_explicit (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : NameOf f k) (hg : NameOf g σ) :
    let p : Parameters := ⟨k, σ, hk, hs, RationalOrder.states⟩
    let m := Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1))
      (shift_name hf) (shift_name hg)
    let e := (Oracle.output m).e
    RealOutput p _ m ∧
      minimizers p.orderedModel = PairStatement.surviving e.width e.score ∧
      PairStatement.optima k σ =
        (fun r => PairStatement.policy σ (p.orderedModel.T r) (p.orderedModel.d r)) ''
          PairStatement.surviving e.width e.score := by
  intro p m e
  obtain ⟨h,hmin,hpair⟩ := construction_and_pairs k σ hk hs f g hf hg
  refine ⟨h,hmin.trans (tests_eq e).symm,?_⟩
  rw [tests_eq e]
  exact (classes_eq p.orderedModel).trans (hpair.trans (congrArg (Set.image (decode p.orderedModel)) hmin))

end Wits.Gaussian.V14.Registration
end
end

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
end

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Registration
open Parameters Search AllPairs
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
set_option autoImplicit false
variable {p : Parameters} {a : Oracle.Plant}

def record (m : Oracle.Matches a p) : PairStatement.Record :=
  let w := Oracle.output m
  ⟨Oracle.dims a,w.e.score,p.orderedModel.F,Oracle.choose a,
    Oracle.first a,Oracle.second a,w.U,w.d,Oracle.lo a,Oracle.hi a,
    p.orderedModel.T,p.orderedModel.d⟩

theorem run_eq (m : Oracle.Matches a p) :
    (record m).seq = (Oracle.output m).e.seq := by
  change Machine.run (Oracle.scores a) = _
  rw [← Oracle.program_scores m]
  exact funext (Machine.identical_selection (Oracle.output m).rational_input)

theorem gate_eq (m : Oracle.Matches a p) (n : ℕ) (r : Bits) :
    (record m).eligible n r ↔ (Oracle.output m).e.Eligible n ((record m).seq n) r := by
  let e := (Oracle.output m).e
  change (trunc (e.width n) r = r ∧
      (∀ t, e.scoreAt n r ≤ e.scoreAt n t + 3 * η n) ∧
      PairStatement.before ((record m).seq n) r) ↔
    trunc (e.width n) r = r ∧ e.pass n r ∧ Before ((record m).seq n) r
  rw [before_compare]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · exact fun h => h (e.min_score n).choose
  intro h t
  exact h.trans (add_le_add_left ((e.min_score n).choose_spec t) _)

theorem scan_eq (m : Oracle.Matches a p) : (record m).Scan := by
  have hp := Oracle.plan_correct m
  let w := Oracle.output m
  refine ⟨hp.1,hp.2.2,?_,w.e.err,rfl,?_,?_⟩
  · intro n s
    obtain ⟨z,hz⟩ := w.rational n (trunc (w.e.width n) s)
    exact ⟨z,hz.symm⟩
  · intro n
    have he := run_eq m
    have h := w.e.rule n
    constructor
    · rw [gate_eq,he]
      exact h.1
    intro t ht
    rw [gate_eq,he] at ht
    rw [he]
    exact (before_compare _ _).mp (h.2 _ ht)
  intro n
  have he := (Oracle.output m).rational_endpoints n
  rw [Oracle.program_scores m] at he
  exact ⟨(w.e.min_score n).choose,(w.e.min_score n).choose_spec,he⟩

theorem output_iff (m : Oracle.Matches a p) :
    (record m).output p.k p.σ ↔ RealOutput p a m := by
  rw [display_iff]
  constructor
  · rintro ⟨h₁,h₂,_,h₄⟩
    exact ⟨h₁,h₂,never_empty m,h₄⟩
  rintro ⟨h₁,h₂,_,h₄⟩
  exact ⟨h₁,h₂,fun n => ⟨_,((scan_eq m).pick n).1⟩,h₄⟩

theorem joint_iff (m : Oracle.Matches a p) :
    (record m).joint p.k p.σ ↔
      RealOutput p a m ∧
        minimizers p.orderedModel = survivors (Oracle.output m).e ∧
        optima p.orderedModel = decode p.orderedModel '' minimizers p.orderedModel := by
  let e := (Oracle.output m).e
  change ((record m).Scan ∧ (record m).output p.k p.σ ∧
    minimizers p.orderedModel = PairStatement.surviving e.width e.score ∧
    PairStatement.optima p.k p.σ = decode p.orderedModel '' PairStatement.surviving e.width e.score) ↔ _
  rw [output_iff,tests_eq]
  have hc : PairStatement.optima p.k p.σ = optima p.orderedModel := classes_eq p.orderedModel
  rw [hc]
  constructor
  · rintro ⟨_,ho,hs,ha⟩
    exact ⟨ho,hs,ha.trans (congrArg (Set.image (decode p.orderedModel)) hs.symm)⟩
  rintro ⟨ho,hs,ha⟩
  exact ⟨scan_eq m,ho,hs,ha.trans (congrArg (Set.image (decode p.orderedModel)) hs)⟩

/-- The algorithm is fixed by its two input names, with no witness of
optimality or asymptotic convergence among the inputs. -/
def algorithm (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : PairStatement.names f k) (hg : PairStatement.names g σ) :
    PairStatement.Record :=
  let p : Parameters := ⟨k,σ,hk,hs,RationalOrder.states⟩
  record (Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1))
    (shift_name hf) (shift_name hg))

theorem construction_with_all_pairs (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : PairStatement.names f k) (hg : PairStatement.names g σ) :
    (algorithm k σ hk hs f g hf hg).joint k σ := by
  let p : Parameters := ⟨k,σ,hk,hs,RationalOrder.states⟩
  let m := Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1))
    (shift_name hf) (shift_name hg)
  exact (joint_iff m).mpr (construction_and_pairs k σ hk hs f g hf hg)

#check @run_eq
#print axioms run_eq
#check @gate_eq
#print axioms gate_eq
#check @scan_eq
#print axioms scan_eq
#check @output_iff
#print axioms output_iff
#check @joint_iff
#print axioms joint_iff
#check @construction_with_all_pairs
#print axioms construction_with_all_pairs
end Wits.Gaussian.V14.Registration
end
end

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Registration
open PairStatement
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Class membership is equivalent to optimality of this particular admissible
pair, because equality of the receiver Lebesgue-a.e. implies equality of its
executed actions under the independent Gaussian noise. -/
theorem representative_iff (k σ : ℝ) (s h : PairStatement.Law) (ha : PairStatement.admissible σ s h) :
    (∀ u v, PairStatement.admissible σ u v → PairStatement.cost k σ s h ≤ PairStatement.cost k σ u v) ↔
    PairStatement.policy σ s h ∈ PairStatement.optima k σ := by
  constructor
  · exact fun hmin => ⟨s,h,ha,hmin,rfl⟩
  rintro ⟨u,v,hu,hmin,he⟩
  have hm : (s,h) ∈ PairStatement.policy σ u v := by
    rw [he]
    exact ⟨Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl⟩
  have hc : PairStatement.cost k σ s h = PairStatement.cost k σ u v :=
    same_cost (same_of_ae ha.1 ha.2.1 hu.1 hu.2.1 hm.1 hm.2) (k^2)
  exact fun a b hab => hc.le.trans (hmin a b hab)

/-- Both directions refer to the tests of the same construction as Theorem 3.1.
The input names may be arbitrary names satisfying the requested precision. -/
theorem joint_representatives (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : PairStatement.names f k) (hg : PairStatement.names g σ) :
    let w := algorithm k σ hk hs f g hf hg
    w.joint k σ ∧ ∀ s h, PairStatement.admissible σ s h →
      ((∀ u v, PairStatement.admissible σ u v → PairStatement.cost k σ s h ≤ PairStatement.cost k σ u v) ↔
        ∃ r ∈ PairStatement.surviving w.width w.score, PairStatement.policy σ (w.T r) (w.d r) = PairStatement.policy σ s h) := by
  intro w
  have h : w.joint k σ := construction_with_all_pairs k σ hk hs f g hf hg
  refine ⟨h,?_⟩
  intro s d ha
  exact (representative_iff k σ s d ha).trans
    (Iff.of_eq (congrArg (fun C : Set (Set (PairStatement.Law × PairStatement.Law)) => PairStatement.policy σ s d ∈ C) h.2.2.2))

/-- Mathematical existence of rational names, without assuming that every
real input is computable. -/
theorem all_positive_joint (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ (f g : ℕ → ℚ) (hf : PairStatement.names f k) (hg : PairStatement.names g σ),
      (algorithm k σ hk hs f g hf hg).joint k σ := by
  obtain ⟨f,hf⟩ := name_exists k
  obtain ⟨g,hg⟩ := name_exists σ
  exact ⟨f,g,hf,hg,construction_with_all_pairs k σ hk hs f g hf hg⟩

#check @representative_iff
#print axioms representative_iff
#check @joint_representatives
#print axioms joint_representatives
#check @all_positive_joint
#print axioms all_positive_joint
end Wits.Gaussian.V14.Registration
end
end


@[expose] public section
noncomputable section
namespace Wits.Gaussian.V14.Registration
theorem joint_claim : PairStatement.JointClaim algorithm := construction_with_all_pairs
#check @joint_claim
#print axioms joint_claim
end Wits.Gaussian.V14.Registration
end
end
