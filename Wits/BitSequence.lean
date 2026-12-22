/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitRates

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

def through (k : ℚ) (hs : 0 < σ) (H T S i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), stageWork (widthQ k hs j) H T S j

theorem through_bound (p : Parameters) (hk : (k:ℝ) = p.k) (he : (σ:ℝ) = p.σ)
    (hs : 0 < σ) (H T S : ℕ) : ∃ C : ℕ, ∀ i, through k hs H T S i ≤ 2^(C*(i+1)^2) := by
  let w := schedule p hk he hs
  obtain ⟨C,hC⟩ := fast_rate k hs H T S
  refine ⟨1+2*(100*w.A)^2+C,?_⟩
  intro i
  unfold through
  rw [add_mul,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ (w.descriptions i))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => (stage_le _ _ _ _ _).trans ?_
  apply Nat.mul_le_mul_left
  refine (hC j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_))
  exact (show j+1 ≤ i+1 from Finset.mem_range.mp hj).trans (Nat.le_self_pow (by decide) _)

theorem covered_bound (p : Parameters) (hk : (k:ℝ) = p.k) (he : (σ:ℝ) = p.σ)
    (hs : 0 < σ) (H T S : ℕ) : ∃ C : ℕ, ∀ b : ℕ, 1 ≤ b →
      b ≤ coverIndex k hs b + 1 ∧ through k hs H T S (coverIndex k hs b) ≤ 2^(C*b^2) := by
  obtain ⟨C,hC⟩ := through_bound p hk he hs H T S
  obtain ⟨D,hD⟩ := index_linear k hs
  refine ⟨C*D^2,fun b hb => ⟨(hD b hb).1,(hC _).trans ?_⟩⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hD b hb).2 _))

theorem Rates.sweep (h : Rates k hs H T S) (i : ℕ) (A : List (Word (widthQ k hs i))) (ha : AllWords A) :
    let d := widthQ k hs i
    let r := BitCost.sweep i (inputs k hs i) (selectQ k hs i) A
    let W := peak i d (allowanceAt S i)
    r.lo = lowerQ k hs i ∧ r.hi = upperQ k hs i ∧
    r.keep.toFinset = listQ k hs i ∧ r.next = selectQ k hs (i+1) ∧
    Fits r.lo W ∧ Fits r.hi W ∧
    allowanceAt H i+A.length*(allowanceAt T i+allowanceAt S i)+r.visits*block W ≤
      stageWork d H T S i := by
  obtain ⟨hl,hu,hk,hn,hv⟩ := sweep_exact ha i (inputs k hs i) (selectQ k hs i)
  obtain ⟨_,_,hl',hu',_⟩ := scratch (h.widths i) i
  refine ⟨hl,hu,hk,hn,hl.symm ▸ hl',hu.symm ▸ hu',?_⟩
  rw [ha.length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _

end Wits.Gaussian.BitCost
