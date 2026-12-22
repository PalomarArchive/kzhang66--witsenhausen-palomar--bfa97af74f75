/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitQuad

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

theorem in_label {m n : ℕ} {j : ℤ} (hj : j ∈ labels m n) :
    |(j:ℚ)| ≤ m*((n:ℚ)+1) ∧ |((j:ℚ)+1/2)/(n+1)| ≤ (m:ℚ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  have h1 : -(m*((n:ℚ)+1)) ≤ (j:ℚ) := by unfold edge at hl; exact_mod_cast hl
  have h2 : (j:ℚ)+1 ≤ m*((n:ℚ)+1) := by
    have hh : j+1 ≤ edge m n := hu
    unfold edge at hh
    exact_mod_cast hh
  rw [abs_div,abs_of_pos (by positivity : (0:ℚ)< n+1),div_le_iff₀ (by positivity)]
  constructor <;> apply abs_le.mpr <;> constructor <;>linarith

theorem label_small (hm : Few q m) (hn : Few q n) :
    Small (q ∘ parent (gridOf m n)) (fun z => (z.1.2:ℚ)) := by
  apply ((hm.small.mul (hn.small.add (Small.const 1))).restrict _).bound
  intro z
  exact (in_label z.2).1

theorem lookup_small (hn : Few q n) : Small q (fun i => atIndex (n i)) := by
  apply (hn.small.add (Small.const 1)).bound
  intro i
  let j := n i
  have he := RationalOrder.first_N (n := j) (Nat.lt_succ_self j)
  have hf : |((atIndex j).num:ℚ)| ≤ j+1 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (show (atIndex j).num.natAbs ≤ j+1 from by omega)
  have hg : (1:ℚ) ≤ (atIndex j).den := by exact_mod_cast (atIndex j).den_pos
  have hh := (div_le_self (abs_nonneg ((atIndex j).num:ℚ)) hg).trans hf
  rwa [← abs_of_pos (zero_lt_one.trans_le hg),← abs_div,Rat.num_div_den] at hh

theorem Fast.mid (hj : FastZ X j) (hn : FastN X n) :
    Fast X (fun i => ((j i:ℚ)+1/2)/(n i+1)) :=
  (hj.cast.add (Fast.const _)).div (hn.1.add (Fast.const 1))

theorem Fast.loc (hj : FastZ X j) (hn : FastN X n) (hu : Fast X u) (a : ℚ) :
    Fast X (fun i => wall a (u i) (n i) (j i)) :=
  ((hj.cast.div (hn.1.add (Fast.const 1))).sub hu).div (Fast.const a)

theorem Small.loc (hj : Small q (fun i => (j i:ℚ))) (hu : Small q u) (a : ℚ) (n : ι → ℕ) :
    Small q (fun i => wall a (u i) (n i) (j i)) :=
  ((hj.step n).sub hu).div a

theorem next_small (hj : Small q (fun i => (j i:ℚ))) :
    Small q (fun i => ((j i+1:ℤ):ℚ)) := by
  simpa only [Int.cast_add,Int.cast_one] using hj.add (Small.const 1)

theorem tol_fast (hq : FastN X X.stage) : Fast X (fun i => tolerance (X.stage i)) :=
  ((Fast.const (1/2)).pow (hq.add (FastN.const 4))).div (Fast.const 100)

end Wits.Gaussian.BitCost
