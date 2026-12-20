/- Registration of the existing v14 Theorem 3.1 with the all-pairs corollary.
   The same finite tests serve every admissible representative. -/
module
public import WitsProof

@[expose] public section
noncomputable section
namespace Wits.Gaussian.V14.Registration
open PairStatement MeasureTheory
set_option autoImplicit false

/-- This formulation displays the measures used to compare the two laws.
The decoded signal and receiver are identified up to source and Lebesgue
null sets respectively. -/
theorem same_policy_iff (σ : ℝ) (t u s h : Law) :
    policy σ t u = policy σ s h ↔ (s =ᵐ[PairStatement.source σ] t ∧ h =ᵐ[volume] u) := by
  constructor
  · intro e
    have hm : (s,h) ∈ policy σ t u := by
      rw [e]
      exact ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
    exact hm
  · rintro ⟨a,b⟩
    ext z
    exact ⟨fun p => ⟨p.1.trans a.symm, p.2.trans b.symm⟩,
           fun p => ⟨p.1.trans a, p.2.trans b⟩⟩

/-- For all positive real parameters the input names exist. For every
choice of such names, the construction and the characterization of every
admissible optimal pair use one record and one family of finite tests. -/
theorem v14_joint (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ) :
    (∃ f g, names f k ∧ names g σ) ∧
    ∀ (f g : ℕ → ℚ) (hf : names f k) (hg : names g σ),
      let w := algorithm k σ hk hs f g hf hg
      w.joint k σ ∧ ∀ s h, admissible σ s h →
        ((∀ a b, admissible σ a b → cost k σ s h ≤ cost k σ a b) ↔
          ∃ r ∈ surviving w.width w.score,
            s =ᵐ[PairStatement.source σ] w.T r ∧ h =ᵐ[volume] w.d r) := by
  obtain ⟨f₀,hf₀⟩ := name_exists k
  obtain ⟨g₀,hg₀⟩ := name_exists σ
  refine ⟨⟨f₀,g₀,hf₀,hg₀⟩, ?_⟩
  intro f g hf hg w
  obtain ⟨hw, hall⟩ := joint_representatives k σ hk hs f g hf hg
  refine ⟨hw, ?_⟩
  intro s h ha
  apply (hall s h ha).trans
  exact exists_congr fun r => and_congr_right fun _ => same_policy_iff σ (w.T r) (w.d r) s h
end Wits.Gaussian.V14.Registration
end
end
