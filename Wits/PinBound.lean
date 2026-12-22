/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinModel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}
theorem pin_shift {M : Mesh a b n} (hp : H.pinned E M P) (hc : 0 < c) (he : E ⊆ {a,b})
    (hb : ∀ x ∈ Icc a b, |H.bias x| < c)
    (hd : ∀ i < n, ∀ s, |H.defect M i s| < c*H.margin M i s) :
    ∀ i ≤ n, |H.shift n P (M.edge i)| < c := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => |H.shift n P (M.edge i)|) ⟨n,by simp⟩
  have hmax : ∀ i ≤ n, |H.shift n P (M.edge i)| ≤ |H.shift n P (M.edge j)| :=
    fun i hi => hm i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  intro i hi
  apply (hmax i hi).trans_lt
  by_contra! hh
  let A := fun k => ∫ y in M.edge k..M.edge (k+1), H.force M P (M.edge j) y
  have h1 : ∀ k < n, incident M k (M.edge j) → 0 < A k :=
    fun k hk h => H.force_side hp.2.1 hk h hmax hc hh (hd k hk)
  have hnj : M.edge j ∉ E := by
    intro hj'
    rw [shift,hp.2.2.1 _ hj',sub_self,mul_zero,zero_sub,abs_neg] at hh
    exact (not_le.mpr (hb _ (M.node (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))) hh
  have hz := H.pin_force hp he hnj
  rw [M.total_int (H.force_cont hp.2.1 _)] at hz
  apply (ne_of_gt (show 0 < ∑ k ∈ Finset.range n, A k from ?_)) hz
  apply Finset.sum_pos'
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases h : incident M k (M.edge j)
    · exact (h1 _ hk' h).le
    exact (H.zero_away hk' h).ge
  obtain ⟨m,hm,_,hy⟩ := M.left_covered (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨m,Finset.mem_range.mpr hm,h1 _ hm ?_⟩
  rcases hy with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pin_uniform (he : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.pinned E (M n) (U n)) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |U n x - H.T x| ≤ C/(L n:ℝ)^2 := by
  obtain ⟨D,hD,hd⟩ := H.width_le
  obtain ⟨B,hB,hb⟩ := cont_bound H.bc
  obtain ⟨Q,hQ,hq⟩ := cont_bound H.qc
  refine ⟨(B+1)+B+Q*D^2,by positivity,?_⟩
  have hc : 0 < B+1 := by positivity
  filter_upwards [defect_small hl hg hc] with n hd'
  have hn := pin_shift (hp n) hc he (fun x hx => (hb x hx).trans_lt (lt_add_one _)) hd'
  have hN := (M n).hn
  have hh (i) (hi : i ≤ L n) :
      |U n ((M n).edge i)-H.T ((M n).edge i)| ≤ (B+1+B)/(L n:ℝ)^2 := by
    have h := (abs_sub_le ((L n:ℝ)^2*(H.T ((M n).edge i)-U n ((M n).edge i)))
      (H.bias ((M n).edge i)) 0).trans
        (add_le_add (hn i hi).le (by rw [sub_zero];exact hb _ ((M n).node hi) : |H.bias ((M n).edge i)-0| ≤ B))
    rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)] at h
    rw [abs_sub_comm,le_div_iff₀' (by positivity)]
    exact h
  intro x hx
  apply (abs_sub_le (U n x) ((M n).line H.T x) (H.T x)).trans
  apply (add_le_add (interp_nodes (hp n).2.1 hh hx)
    (interp_grid hQ.le H.first H.second hq (hd (hg n)) hx)).trans
  exact le_of_eq (by rw [div_pow];ring)
end Branch
end Wits.Gaussian.Spline
