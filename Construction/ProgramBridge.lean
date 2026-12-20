/- The input names and every output are the ones in the v14 formalization.
This comparison only changes the vocabulary in the statement. -/
module
public import ProgramStatement
public import OutputBridge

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
