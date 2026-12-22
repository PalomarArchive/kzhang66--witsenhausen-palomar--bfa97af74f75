/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitArithmetic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}

theorem signal_fits {u : ℚ} {k l : ℕ} (h : u ∈ nodes k l) :
    Fits u (2*k*(l+1)+l+3) := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  have he : |j| ≤ edge k l := abs_le.mpr (Finset.mem_Icc.mp hj)
  have hh : |j| ≤ ((k*(l+1):ℕ):ℤ) := by simpa [edge] using he
  have h1 : Fits (j:ℚ) (k*(l+1)) := Fits.integer (hh.trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := k*(l+1))).le))
  have h2 : Fits ((l:ℚ)+1) (l+1) := by simpa using Fits.nat (l+1)
  have h3 : Fits (2:ℚ) 2 := by simpa using Fits.nat 2
  unfold node
  simp only [div_eq_mul_inv]
  exact ((h1.mul h2.inv).mul h3.inv).mono (by nlinarith)

theorem Run.fits {ι : Type} {X : Env ι} {f : ι → ℚ} {w : ι → ℕ} (h : Run X f w) :
    ∀ i, Fits (f i) (w i) := by
  induction h with
  | literal X x => exact fun _ => (Fits.of_rat _).mono (Nat.le_succ _)
  | read _ h => exact fun i => (h i).mono (Nat.le_succ _)
  | lift I _ _ ih => exact fun i => ih (parent I i)
  | widen _ h ih => exact fun i => (ih i).mono (h i)
  | unary op _ ih => exact fun i => op.fits (ih i)
  | binary op _ _ ih k => exact fun i => op.fits (ih i) (k i)
  | branch _ _ _ _ _ _ ih k =>
    intro i
    dsimp only
    split
    · exact (ih i).mono (by omega)
    · exact (k i).mono (by omega)
  | @index _ _ n _ op h _ _ =>
    intro i
    dsimp only
    have he : op (n i) ≤ n i := by cases h;exact Nat.sqrt_le_self _;exact Nat.log2_le_self _
    exact (Fits.nat _).mono (by omega)
  | @rationals _ _ n _ _ _ =>
    intro i
    dsimp only
    apply (Fits.of_rat _).mono
    apply le_trans _ (Nat.le_self_pow (by decide : 16 ≠ 0) _)
    have h := RationalOrder.bounded (atIndex (n i))
    rw [index_at] at h
    omega
  | @digits _ X j n _ _ b _ _ _ _ =>
    intro i
    apply Fits.of_abs _ ((rank (strand (X.stream i) b (j i)) (n i)):ℤ) (by simp)
    rw [Nat.abs_cast]
    apply (show (rank (strand (X.stream i) b (j i)) (n i):ℚ) ≤ 2^n i by
      exact_mod_cast (rank_bound _ _).le).trans
    apply pow_le_pow_right₀ (by norm_num)
    apply le_trans _ (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    omega
  | power _ _ ih _ =>
    intro i
    exact ((ih i).pow _).mono (by nlinarith)
  | @range _ _ F n u w _ _ _ ih =>
    intro i
    apply (Fits.sum (a := w i) (Finset.range (n i)) (F i)
      (fun j hj => ih ⟨(i,j),hj⟩)).mono
    rw [Finset.card_range];nlinarith
  | @grid _ _ F m n u v w _ _ _ _ _ ih =>
    intro i
    apply (Fits.sum (a := w i) (labels (m i) (n i)) (F i)
      (fun j hj => ih ⟨(i,j),hj⟩)).mono
    rw [label_count]
    exact Nat.mul_le_mul (by omega) (by omega)
  | minimize _ _ _ _ _ _ =>
    intro i
    exact (signal_fits (chooseSignal_ok _ _ _).1).mono
      (Nat.le_mul_of_pos_right _ (by omega))

end Wits.Gaussian.BitCost
