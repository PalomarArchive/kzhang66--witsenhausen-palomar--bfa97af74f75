/- Statement comparison for the v14 registration copy. -/
module
public import PairStatement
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
