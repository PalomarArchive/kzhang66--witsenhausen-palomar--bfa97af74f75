/- Registration of the existing v14 construction and its all-pairs consequence.
We keep both almost-everywhere conventions explicit when passing from
classes of laws to individual feasible representatives. -/
module
public import ProgramBridge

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
