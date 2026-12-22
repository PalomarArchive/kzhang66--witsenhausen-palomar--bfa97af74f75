/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitMass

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

theorem fast_digit (hn : FastN X N) (hj : FastN X n) (b : Bool) :
    Fast X (fun i => digit (X.stream i) b (N i) (n i)) :=
  (Fast.const 1).sub ((Fast.const 2).mul ((hj.digits hn b).mul ((Fast.const (1/2)).pow hn)))

theorem small_digit (hN : Linear X.stage N) (n : ι → ℕ) (b : Bool) :
    Small X.stage (fun i => digit (X.stream i) b (N i) (n i)) := by
  have h1 : Small X.stage (fun i => (rank (strand (X.stream i) b (n i)) (N i):ℚ)) := by
    refine hN.two.bound fun i => ?_
    rw [Nat.abs_cast]
    exact_mod_cast (rank_bound _ _).le
  have h2 : Small X.stage (fun i => (1/2:ℚ)^N i) :=
    (Small.const 1).bound (fun i => by
      rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ (1/2:ℚ)^N i)]
      exact pow_le_one₀ (by norm_num) (by norm_num))
  exact (Small.const 1).sub ((Small.const 2).mul (h1.mul h2))

theorem fast_term (hn : FastN X N) (hj : FastN X n) :
    Fast X (fun i => qTerm (N i) (X.stream i) (n i)) := by
  have hu := hj.add (FastN.const 1)
  exact (((Fast.const 2).div (hu.op .root).1).pow hu).mul (fast_digit hn hj false)

theorem fast_poly (hn : FastN X N) (hy : Fast X u) :
    Fast X (fun i => qP (N i) (X.stream i) (u i)) ∧
    Fast X (fun i => qD (N i) (X.stream i) (u i)) := by
  let I := rangeOf N
  have hj := range_input hn
  have hh := fast_term (hn.lift I Nat.cast) hj
  have hu := hy.lift I Nat.cast
  constructor
  · unfold qP
    apply fast_range hn
    exact hh.mul (hu.pow (hj.add (FastN.const 1)))
  unfold qD
  apply fast_range hn
  exact hh.mul ((hj.1.add (Fast.const 1)).mul (hu.pow hj))

theorem fast_exp (ha : Fast X f) (hb : Fast X g) (hf : Small X.stage f)
    (hg : Small X.stage (fun i => (g i)⁻¹)) :
    Fast X (fun i => expQ (f i) (g i)) := by
  have hm := ((ha.power 2).div hb).ceil (by simpa only [div_eq_mul_inv] using (hf.pow 2).mul hg)
  have hn := hm.add (FastN.const 1)
  exact ((Fast.const 1).add (ha.div hn.1)).inv.pow hn

end Wits.Gaussian.BitCost
