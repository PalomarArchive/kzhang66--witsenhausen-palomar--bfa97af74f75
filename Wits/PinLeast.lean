/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinSystem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} (H : Branch p a b) {M : Mesh a b n}
theorem pinned_unique (he : E ⊆ {a,b}) (M : Mesh a b n) : ∃! P, H.pinned E M P := by
  classical
  obtain ⟨q,hq⟩ := H.system_surj M E (fun j =>
    if M.edge j ∈ E then H.T (M.edge j) else H.pair H.T (nodeTest M (M.edge j)))
  let P := (Icc a b).piecewise (synth M q) H.T
  have hP (x) (hx : x ∈ Icc a b) : P x = synth M q x := piecewise_eq_of_mem _ _ _ hx
  have ha : M.affine P := by
    intro i hi t ht
    rw [hP _ (M.subset hi (M.blend_mem hi ht)),hP _ (M.node hi.le),
      hP _ (M.node hi),(synth_affine M q) i hi _ ht]
  have hr (j : Fin (n+1)) : (if M.edge j ∈ E then q j else H.gram M q j) =
      if M.edge j ∈ E then H.T (M.edge j) else H.pair H.T (nodeTest M (M.edge j)) := congrFun hq j
  have hpins (x) (hx : x ∈ E) : P x = H.T x := by
    obtain ⟨j,hj⟩ : ∃ j : Fin (n+1), x = M.edge j := by
      rcases he hx with h|h
      · exact ⟨⟨0,by omega⟩,Eq.trans h M.left.symm⟩
      exact ⟨⟨n,by omega⟩,Eq.trans h M.right.symm⟩
    subst x
    rw [hP _ (M.node (Nat.le_of_lt_succ j.isLt)),synth_node]
    simpa only [if_pos hx] using hr j
  have hz (j : Fin (n+1)) (hj : M.edge j ∉ E) : H.pair (H.T-P) (nodeTest M (M.edge j)) = 0 := by
    have hh : H.pair (synth M q) (nodeTest M (M.edge j)) = H.pair H.T (nodeTest M (M.edge j)) :=
      by have hsimpa := hr j; simp only [if_neg hj] at hsimpa; exact hsimpa
    have hc : ContinuousOn (nodeTest M (M.edge j)) (Icc a b) := (M.line_cont _).continuousOn
    rw [← sub_self (H.pair H.T (nodeTest M (M.edge j))),← hh]
    conv_rhs => lhs;rw [hh]
    unfold pair
    rw [← integral_sub (H.pair_int H.cont hc) (H.pair_int (M.continuous (synth_affine M q)) hc)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [Pi.sub_apply,hP _ hx];ring
  have ho (f : ℝ → ℝ) (hf : M.affine f) (heq : ∀ x ∈ E, f x = 0) : H.pair (H.T-P) f = 0 := by
    have he := H.synth_pair (f := H.T-P) M (sample M f) (H.cont.sub (M.continuous ha))
    rw [Finset.sum_eq_zero (fun j _ => by
      by_cases hj : M.edge j ∈ E
      · rw [sample,heq _ hj,zero_mul]
      rw [hz j hj,mul_zero])] at he
    apply Eq.trans _ he
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [synth_repr M hf hx]
  have he (f : ℝ → ℝ) (hf : M.affine f) (hh : ∀ x ∈ E, f x = H.T x) :=
    H.square_split ha hf (ho _ (affine_diff ha hf) (fun x hx => by
      simp only [Pi.sub_apply,hpins _ hx,hh _ hx,sub_self]))
  have hp : H.pinned E M P := by
    refine ⟨fun x hx => by simp [P,hx],ha,hpins,fun f hf hh => ?_⟩
    rw [he f hf hh]
    apply le_add_of_nonneg_right
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [mul_assoc]
    exact mul_nonneg (H.wp hx).le (mul_self_nonneg _)
  refine ⟨P,hp,?_⟩
  intro f hf
  have hz' : H.pair (P-f) (P-f) = 0 := by
    linarith only [he f hf.2.1 hf.2.2.1,hp.2.2.2 _ hf.2.1 hf.2.2.1,hf.2.2.2 _ ha hpins]
  have heq := H.pair_zero ((M.continuous ha).sub (M.continuous hf.2.1)) hz'
  ext x
  by_cases hx : x ∈ Icc a b
  · exact (sub_eq_zero.mp (show P x-f x = 0 from heq hx)).symm
  rw [hf.1 _ hx,hp.1 _ hx]
end Branch


end Wits.Gaussian.Spline
