/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11NoLinear

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {d : ℕ}
abbrev Coefs (d : ℕ) := Fin (d+1) → Fin (d+1) → ℝ

def boxEval (A : Coefs d) (x y : ℝ) :=
  ∑ i, (∑ j, A i j*y^(j:ℕ))*x^(i:ℕ)

def fromVec {E : Type} [Semiring E] (a : Fin (d+1) → E) : Polynomial E :=
  ∑ i, Polynomial.monomial i.val (a i)

theorem coeff_vec {E : Type} [Semiring E] (a : Fin (d+1) → E) (i : Fin (d+1)) :
    (fromVec a).coeff i.val = a i := by
  rw [fromVec,Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  exact (Polynomial.coeff_monomial_apply).trans (if_neg (fun he => hj (Fin.ext he)))

theorem degree_vec {E : Type} [Semiring E] (a : Fin (d+1) → E) :
    (fromVec a).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [fromVec,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_monomial_apply,if_neg (by omega)]

def boxPoly (A : Coefs d) : BiPoly := fromVec (fun i => fromVec (A i))
def box (d : ℕ) (P : BiPoly) : Coefs d := fun i j => (P.coeff i.val).coeff j.val
def boundedDegrees (d : ℕ) (P : BiPoly) :=
  P.natDegree ≤ d ∧ ∀ i : Fin (d+1), (P.coeff i.val).natDegree ≤ d

theorem coeff_box (A : Coefs d) : box d (boxPoly A) = A := by
  funext i j
  simp only [box,boxPoly,coeff_vec]

theorem degree_box (A : Coefs d) : boundedDegrees d (boxPoly A) :=
  ⟨degree_vec _,fun i => by rw [boxPoly,coeff_vec];apply degree_vec⟩

theorem box_ne {A : Coefs d} (ha : A ≠ 0) : boxPoly A ≠ 0 := by
  intro hz
  apply ha
  rw [← coeff_box A,hz]
  funext i j
  simp [box]

theorem vec_left {E : Type} [Semiring E] {P : Polynomial E} (h : P.natDegree ≤ d) :
    fromVec (fun i : Fin (d+1) => P.coeff i.val) = P := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ d
  · exact coeff_vec _ ⟨n,Nat.lt_succ_of_le hn⟩
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_vec _).trans_lt (not_le.mp hn)),
    Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt (not_le.mp hn))]

theorem box_left {P : BiPoly} (h : boundedDegrees d P) : boxPoly (box d P) = P := by
  unfold boxPoly box
  simp_rw [fun i => vec_left (h.2 i)]
  exact vec_left h.1

theorem box_ne_zero {P : BiPoly} (h : boundedDegrees d P) (hp : P ≠ 0) : box d P ≠ 0 := by
  intro he
  apply hp
  rw [← box_left h,he]
  simp [boxPoly,fromVec]

theorem eval_padded {P : Polynomial ℝ} (h : P.natDegree ≤ d) (y : ℝ) :
    P.eval y = ∑ i : Fin (d+1), P.coeff i.val*y^(i:ℕ) := by
  rw [Polynomial.eval_eq_sum_range,Fin.sum_univ_eq_sum_range
    (fun i => P.coeff i*y^i) (d+1)]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro n _ hn
  rw [Finset.mem_range] at hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),zero_mul]

theorem eval_box {P : BiPoly} (h : boundedDegrees d P) (x y : ℝ) :
    evaluate P x y = boxEval (box d P) x y := by
  have he : evaluate P x y = ∑ i : Fin (d+1), (P.coeff i.val).eval y*x^(i:ℕ) := by
    unfold evaluate
    rw [Fin.sum_univ_eq_sum_range (fun i => (P.coeff i).eval y*x^i) (d+1)]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h.1))
    intro n _ hn
    rw [Finset.mem_range] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
    simp
  rw [he,boxEval]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_padded (h.2 i)]
  rfl

end Wits.Gaussian.V11
