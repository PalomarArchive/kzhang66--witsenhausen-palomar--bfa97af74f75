/- Registration interface for the published v14 proofs.
Theorem 3.1 and its all-optimal-pairs supplement use the same oracle output.
The original declarations and their hypotheses are unchanged. -/
module
public import V14AllOptimalPairs

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Registration
open Parameters Search Grid AllPairs

/-- With supplied rational names, the construction and the characterization
of all optimal pairs hold for the very same sequence of prefix tests. -/
theorem construction_and_pairs (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : NameOf f k) (hg : NameOf g σ) :
    let p : Parameters := ⟨k, σ, hk, hs, RationalOrder.states⟩
    let m := Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1))
      (shift_name hf) (shift_name hg)
    RealOutput p _ m ∧
      minimizers p.orderedModel = survivors (Oracle.output m).e ∧
      optima p.orderedModel = decode p.orderedModel '' minimizers p.orderedModel := by
  intro p m
  exact ⟨theorem_3_1 k σ hk hs f g hf hg, AllPairs.characterization m⟩

/-- Simultaneous existence for all positive parameters. Rational names exist
mathematically. Computing the construction still requires access to them. -/
theorem positive_parameters_and_pairs (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ) :
    let p : Parameters := ⟨k, σ, hk, hs, RationalOrder.states⟩
    ∃ a : Oracle.Plant, ∃ m : Oracle.Matches a p,
      RealOutput p a m ∧
      minimizers p.orderedModel = survivors (Oracle.output m).e ∧
      optima p.orderedModel = decode p.orderedModel '' minimizers p.orderedModel := by
  intro p
  obtain ⟨f, hf⟩ := name_exists k
  obtain ⟨g, hg⟩ := name_exists σ
  exact ⟨_, _, construction_and_pairs k σ hk hs f g hf hg⟩

/-- The rational-input version retains the complete scan and bit-cost clauses. -/
theorem rational_construction (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    let p : Parameters := ⟨k,σ,by exact_mod_cast hk,by exact_mod_cast hs,RationalOrder.states⟩
    let w := Quad.outputQ p (k := k) (σ := σ) rfl rfl hs
    (∀ n x y, (Quad.firstLaw k hs n x:ℝ) = w.U n x ∧ (Quad.secondLaw k hs n y:ℝ) = w.d n y) ∧
    (∃ r, Tendsto (Quad.selectQ k hs) atTop (𝓝 r) ∧
      Selection p.orderedModel (Quad.selectQ k hs) r ∧
      (∀ t, p.orderedModel.F t = p.optimum → Before r t) ∧
      Conclusion p w.U w.d (Quad.lowerQ k hs) (Quad.upperQ k hs)
        (p.orderedModel.T r) (p.orderedModel.d r)) ∧
    StrictMono (Quad.sizeQ k hs) ∧ (∃ D, ∀ n, Quad.sizeQ k hs n ≤ D*(n+1)) ∧
    (∃ H T S C : ℕ, BitCost.Rates k hs H T S ∧ CountedScan k hs H T S ∧
      ∀ n, BitCost.through k hs H T S n ≤ 2^(C*(n+1)^2)) := by
  exact theorem_3_1_rational k σ hk hs

end Wits.Gaussian.V14.Registration
end
