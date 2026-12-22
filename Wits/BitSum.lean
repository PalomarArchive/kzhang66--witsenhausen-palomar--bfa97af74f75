/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitCounts

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}

abbrev Inside {ι α : Type} (I : ι → Finset α) := {z : ι × α // z.2 ∈ I z.1}
def parent (I : ι → Finset α) (z : Inside I) := z.1.1
def arg (I : ι → Finset α) (z : Inside I) := z.1.2
theorem Small.sum (hc : Few q (fun i => (I i).card))
    (hh : Small (q ∘ parent I) (fun z => F (parent I z) (arg I z))) :
    Small q (fun i => ∑ j ∈ I i, F i j) := by
  obtain ⟨C,hC⟩ := hh
  have hm := hc.small.mul (show Small q (fun i => (2:ℚ)^(C*(q i+1))) from
    Linear.two ⟨C,fun _ => le_rfl⟩)
  apply hm.bound
  intro i
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hp : ∀ j ∈ I i, |F i j| ≤ 2^(C*(q i+1)) := fun j hj => hC ⟨(i,j),hj⟩
  exact (Finset.sum_le_sum hp).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem precision_linear {I : ι → Finset ℤ} {F : ι → ℤ → ℚ}
    (hc : Few q (fun i => (I i).card))
    (hh : Small (q ∘ parent I) (fun z => F (parent I z) (arg I z)))
    (he : Small q (fun i => (g i)⁻¹)) :
    Linear q (fun i => precisionFor (I i) (F i) (g i)) := by
  have hu := Small.sum (F := fun i j => |F i j|) hc hh.abs
  simp only [precisionFor,div_eq_mul_inv]
  exact (hu.mul he).ceil.log.plus 1

theorem quad_steps {a b : ι → ℚ} (ha : Small q a) (hb : Small q b) (hg : Small q g) :
    Few q (fun i => count (a i) (b i) (g i)) := by
  have hw := hb.sub ha
  have hd := ha.abs.add hb.abs
  exact ((hw.mul ((hd.pow 4).add (hw.mul hd))).mul (hg.pow 2)).ceil.plus (Few.const 1)

theorem mass_steps {a b : ι → ℚ} (ha : Small q a) (hb : Small q b) (hn : Linear q n) :
    Few q (fun i => count (a i) (b i) (cutoff (n i))) ∧
    Few q (fun i => count (-cutoff (n i)) (cutoff (n i)) (cutoff (n i))) := by
  have hc := (hn.plus 2).two
  exact ⟨quad_steps ha hb hc,quad_steps hc.neg hc hc⟩

theorem tol_inv (q : ι → ℕ) : Small q (fun i => (tolerance (q i))⁻¹) := by
  simpa only [tolerance,Machine.delta,one_div_pow,inv_div,div_div_eq_mul_div,div_one] using
    (Small.const (100:ℚ)).mul (((at_stage q).plus 4).two)

end Wits.Gaussian.BitCost
