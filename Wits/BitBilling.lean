/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitTariff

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

theorem Bill.pay {p : ι → ℕ} (hb : Bill X f n p)
    (hp : ∀ i, p i ≤ tariff (n i)) : Bill X f n (tariff ∘ n) :=
  hb.widen (fun _ => le_rfl) hp

theorem Run.bill (h : Run X f n) : Bill X f n (tariff ∘ n) := by
  change Bill X f n (fun i => tariff (n i))
  induction h with
  | literal X x => exact (Bill.literal X x).pay (fun _ => Nat.le_mul_of_pos_left _ (by omega))
  | read h hn => exact (Bill.read h hn).pay (fun _ => Nat.le_mul_of_pos_left _ (by omega))
  | lift I t _ ih => exact ih.lift I t
  | widen _ h ih => exact ih.widen h (fun i => tariff_mono (h i))
  | unary op _ ih => exact (Bill.unary op ih).pay (fun _ => collect_one le_rfl)
  | binary op _ _ ih k => exact (Bill.binary op ih k).pay (fun _ => collect_one (tariff_plus _ _))
  | branch _ _ _ _ a b c d =>
    refine (Bill.branch a b c d).pay (fun _ => collect_one ?_)
    exact (Nat.add_le_add_right ((Nat.add_le_add_right (tariff_plus _ _) _).trans
      (tariff_plus _ _)) _).trans (tariff_plus _ _)
  | index op _ ih =>
    refine (Bill.index op ih).pay (fun _ => collect le_rfl ?_)
    omega
  | rationals _ ih =>
    refine (Bill.rationals ih).pay (fun _ => collect le_rfl (allowance ?_ ?_)) <;> omega
  | digits b _ _ ih k =>
    refine (Bill.digits b ih k).pay (fun _ => collect (tariff_plus _ _) (allowance ?_ ?_)) <;> omega
  | power _ _ ih k =>
    refine (Bill.power ih k).pay (fun _ => collect (tariff_plus _ _) ?_)
    nlinarith
  | @range _ _ F n u w _ _ ih k =>
    refine (Bill.range (F := F) (w := w) (r := fun i => tariff (w i)) ih k).pay (fun i => ?_)
    refine collect ((Nat.add_le_add_left (tariff_many (n i) (w i)) (tariff (u i))).trans
      (tariff_plus _ _)) ?_
    nlinarith
  | @grid _ _ F m n u v w _ _ _ a b c =>
    refine (Bill.grid (F := F) (w := w) (r := fun i => tariff (w i)) a b c).pay (fun i => ?_)
    refine collect_loop ?_
    generalize 2*m i*(n i+1) = l
    nlinarith
  | @minimize _ _ F m n u v w _ _ _ a b c =>
    refine (Bill.minimize (F := F) (w := w) (r := fun i => tariff (w i)) a b c).pay (fun i => ?_)
    refine collect_loop ?_
    generalize 2*m i*(n i+1) = l
    nlinarith

end Wits.Gaussian.BitCost
