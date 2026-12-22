/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitSequence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}
variable {l N : ι → ℕ} {v : ι → ℤ → ℚ} {u : ι → ℚ}
variable {M : ℕ → ℕ}

open Machine
variable {B i d : ℕ} {F₀ : Word d → ℚ} {z : ℚ} {old : Bits} {A : List (Word d)}
variable {hs : 0 < σ} {H T S : ℕ}

variable {p : Parameters} (hk : (k:ℝ) = p.k) (he : (σ:ℝ) = p.σ)

theorem lemma_4_3_bits (hs : 0 < σ) :
    let w := outputQ p hk he hs
    rationalSquare w.e ∧ p.orderedModel.ApproxTables w.e w.S w.h p.orderedModel.growthCap ∧
    StrictMono (sizeQ k hs) ∧ (∃ D, ∀ i, sizeQ k hs i ≤ D*(i+1)) ∧
    ∃ C : ℕ, Batch (atWord k hs) (description (atWord k hs) k hs)
      (fun x => 2^(C*(x.1+1))) :=
  ⟨(outputQ p hk he hs).squares,(outputQ p hk he hs).approximation,
    (schedule_correct p hk he hs).1,(schedule_correct p hk he hs).2.2,descriptions k hs⟩

theorem theorem_4_1_bits (hs : 0 < σ) :
    let w := outputQ p hk he hs
    (∃ r, Tendsto (selectQ k hs) atTop (𝓝 r) ∧
      (∀ s, p.orderedModel.F s = p.optimum → Before r s) ∧
      p.Guarantees w.U w.d (lowerQ k hs) (upperQ k hs) (p.orderedModel.T r) (p.orderedModel.d r)) ∧
    (∃ H T S C : ℕ, Rates k hs H T S ∧ ∀ i, through k hs H T S i ≤ 2^(C*(i+1)^2)) := by
  obtain ⟨H,T,S,h⟩ := rates k hs
  obtain ⟨C,hC⟩ := through_bound p hk he hs H T S
  exact ⟨executable_construction p hk he hs,H,T,S,C,h,hC⟩

include hk he in
theorem theorem_4_5_bits (hs : 0 < σ) :
    ∃ H T S C D : ℕ, Rates k hs H T S ∧ ∀ b : ℕ, 1 ≤ b →
      let j := coverIndex k hs b
      b ≤ j ∧ j+1 ≤ C*b ∧ through k hs H T S j ≤ 2^(D*b^2) ∧
      ∀ U g, Admissible p.source U g → p.cost U g = p.optimum →
        ∃ v ∈ coverList k hs b,
          let s := Machine.bits v
          let m := cutoffQ k hs j
          let f := signalReal p k σ j m s
          let h := receiveReal σ j m s
          RationalStep f ∧ RationalStep h ∧ Admissible p.source f h ∧
          p.cost f h ≤ p.optimum + 4*η j ∧ p.act f h U g < (1/2:ℝ)^b := by
  obtain ⟨H,T,S,h⟩ := rates k hs
  obtain ⟨C,hC⟩ := index_linear k hs
  obtain ⟨D,hD⟩ := covered_bound p hk he hs H T S
  refine ⟨H,T,S,C,D,h,fun b hb => ⟨?_,(hC b hb).2,(hD b hb).2,?_⟩⟩
  · have hh : b ≤ hit k hs b := (Nat.find_spec (test_exists k hs b)).1
    exact hh.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
  intro U g ha ho
  obtain ⟨v,hv,h1,h2,h3,h4,h5,_⟩ := theorem_4_5_rational_list p hk he hs b U g ha ho
  exact ⟨v,hv,h1,h2,h3,h4,h5⟩

end Wits.Gaussian.BitCost
