/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SizeMeshes

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Complexity
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

theorem label_count (m n : ℕ) : (labels m n).card = 2*m*(n+1) := by
  rw [labels,Int.card_Ico,sub_neg_eq_add,←two_mul,edge,←mul_assoc]
  exact_mod_cast (Int.toNat_natCast (2*m*(n+1)))

theorem node_count (m n : ℕ) : (signals m n).card ≤ 2*m*(n+1)+1 := by
  rw [signals_eq,nodes]
  apply Finset.card_image_le.trans
  rw [Int.card_Icc,sub_neg_eq_add,add_right_comm,←two_mul,edge,←mul_assoc]
  apply le_of_eq
  exact_mod_cast (Int.toNat_natCast (2*m*(n+1)+1))

theorem cells {m n : ℕ → ℕ} (hm : Exp (fun i => (m i:ℚ))) (hn : Exp (fun i => (n i:ℚ))) :
    Exp (fun i => ((labels (m i) (n i)).card:ℚ)) := by
  simp only [label_count,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact ((Exp.const (by norm_num : (0:ℚ) ≤ 2)).mul hm).mul (hn.add (Exp.const zero_le_one))

theorem nodes_cap {m n : ℕ → ℕ} (hm : Exp (fun i => (m i:ℚ))) (hn : Exp (fun i => (n i:ℚ))) :
    Exp (fun i => ((signals (m i) (n i)).card:ℚ)) := by
  apply ((cells hm hn).add (Exp.const zero_le_one)).from_le (fun _ => by positivity)
  intro i
  rw [label_count]
  exact_mod_cast node_count _ _

def triples (σ : ℚ) (q m : ℕ) :=
  (labels m (stateCount m)).card*(signals m (stateCount m)).card*
    (labels m (obsCount σ q m)).card

theorem grid_count {m : ℕ → ℕ} {A : ℕ} (hm : ∀ q, m q^2 ≤ A*(q+1)) {σ : ℚ} (hs : 0 < σ) :
    ∃ C : ℕ, ∀ q, triples σ q (m q) ≤ 2^(C*(q+1)) := by
  obtain ⟨C,hC⟩ := ((cells (cap_m hm) (cap_states hm)).mul
    (nodes_cap (cap_m hm) (cap_states hm))).mul (cells (cap_m hm) (cap_obs hm hs))
  exact ⟨C,fun q => by have he := (hC q).2;dsimp only at he;unfold triples;exact_mod_cast he⟩

theorem real_grid (a : Oracle.Plant) :
    ∃ C : ℕ, ∀ q, triples (Oracle.size a.s) q (Oracle.rad a q) ≤ 2^(C*(q+1)) := by
  obtain ⟨p,h⟩ := Oracle.has_model a
  exact grid_count (Oracle.plan h).linear (Oracle.size_pos _)

theorem rational_grid (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
    (hp : 0 < σ) : ∃ C : ℕ, ∀ q, triples σ q (cutoffQ k hp q) ≤ 2^(C*(q+1)) :=
  grid_count (schedule p hk hs hp).linear hp

end Wits.Gaussian.Complexity
