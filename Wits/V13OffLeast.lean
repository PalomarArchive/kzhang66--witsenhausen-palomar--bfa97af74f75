/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffGram

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

theorem affine_diff (hf : M.affine f) (hg : M.affine g) : M.affine (f-g) := by
  intro i hi t ht
  simp only [Pi.sub_apply,hf i hi _ ht,hg i hi _ ht]
  unfold blend;ring

theorem square_split (hf : M.affine f) (hg : M.affine g)
    (ho : H.pair (H.T-f) (f-g) = 0) :
    H.normErr g = H.normErr f + H.pair (f-g) (f-g) := by
  have h1 := H.cont.fun_sub (M.continuous hf)
  have h2 := (M.continuous hf).fun_sub (M.continuous hg)
  have hi := (H.wc.fun_mul (h1.fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have hj := H.pair_int h2 h2
  have hk := (H.pair_int h1 h2).const_mul (2:ℝ)
  have hm : IntegrableOn (fun x => H.w x*(H.T x-f x)^2+H.w x*(f x-g x)*(f x-g x))
      (Icc a b) volume := hi.fun_add hj
  have h : H.normErr g = H.normErr f + H.pair (f-g) (f-g) + 2*H.pair (H.T-f) (f-g) := by
    unfold normErr pair
    simp only [Pi.sub_apply]
    rw [← integral_const_mul,← integral_add hi hj,← integral_add hm hk]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [ho,mul_zero,add_zero] at h
  exact h

theorem projection_unique (M : Mesh a b n) : ∃! P, H.projects M P := by
  classical
  obtain ⟨q,hq⟩ := H.gram_surj M (fun j => H.pair H.T (nodeTest M (M.edge j)))
  let P := (Icc a b).piecewise (synth M q) H.T
  have hP (x) (hx : x ∈ Icc a b) : P x = synth M q x := piecewise_eq_of_mem _ _ _ hx
  have ha : M.affine P := by
    intro i hi t ht
    rw [hP _ (M.subset hi (M.blend_mem hi ht)),hP _ (M.node hi.le),
      hP _ (M.node hi),(synth_affine M q) i hi _ ht]
  have hz (j : Fin (n+1)) : H.pair (H.T-P) (nodeTest M (M.edge j)) = 0 := by
    have hh : H.pair (synth M q) (nodeTest M (M.edge j)) = H.pair H.T (nodeTest M (M.edge j)) :=
      congrFun hq j
    have hc : ContinuousOn (nodeTest M (M.edge j)) (Icc a b) := (M.line_cont _).continuousOn
    rw [← sub_self (H.pair H.T (nodeTest M (M.edge j))),← hh]
    conv_rhs => lhs;rw [hh]
    unfold pair
    rw [← integral_sub (H.pair_int H.cont hc) (H.pair_int (M.continuous (synth_affine M q)) hc)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [Pi.sub_apply,hP _ hx];ring
  have ho (f : ℝ → ℝ) (hf : M.affine f) : H.pair (H.T-P) f = 0 := by
    have he := H.synth_pair (f := H.T-P) M (sample M f) (H.cont.sub (M.continuous ha))
    simp only [hz,mul_zero,Finset.sum_const_zero] at he
    apply Eq.trans _ he
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [synth_repr M hf hx]
  have he (f : ℝ → ℝ) (hf : M.affine f) :=
    H.square_split ha hf (ho _ (affine_diff ha hf))
  have hp : H.projects M P := by
    refine ⟨fun x hx => by simp [P,hx],ha,fun f hf => ?_⟩
    rw [he f hf]
    apply le_add_of_nonneg_right
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [mul_assoc]
    exact mul_nonneg (H.wp hx).le (mul_self_nonneg _)
  refine ⟨P,hp,?_⟩
  intro f hf
  have hz' : H.pair (P-f) (P-f) = 0 := by
    linarith only [he f hf.2.1,hp.2.2 _ hf.2.1,hf.2.2 _ ha]
  have heq := H.pair_zero ((M.continuous ha).sub (M.continuous hf.2.1)) hz'
  ext x
  by_cases hx : x ∈ Icc a b
  · exact (sub_eq_zero.mp (show P x-f x = 0 from heq hx)).symm
  rw [hf.1 _ hx,hp.1 _ hx]
end Branch

end Wits.Gaussian.Spline.Off
