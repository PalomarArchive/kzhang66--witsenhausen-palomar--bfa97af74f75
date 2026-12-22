/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
structure Probe {p : Parameters} {a b : ℝ} (D : Branch p a b) where
  T : ℝ → ℝ
  d : ℝ → ℝ
  q : ℝ → ℝ
  smooth : Smooth a b T d q

namespace Probe
variable (H : Probe D) {M : Mesh a b n}
def bias (x : ℝ) := D.tilt H.q x
theorem cont : ContinuousOn H.T (Icc a b) := fun x hx => (H.smooth.first x hx).continuousWithinAt
theorem bc : ContinuousOn H.bias (Icc a b) := D.tilt_cont H.smooth.cont
def normErr (P : ℝ → ℝ) := ∫ x in Icc a b, D.w x*(H.T x-P x)^2
def projects (M : Mesh a b n) (P : ℝ → ℝ) :=
  (∀ x ∉ Icc a b, P x = H.T x) ∧ M.affine P ∧
  ∀ V, M.affine V → H.normErr P ≤ H.normErr V

theorem normal (hp : H.projects M P) {V : ℝ → ℝ} (hv : M.affine V) :
    (∫ x in Icc a b, D.w x*(H.T x-P x)*V x) = 0 := by
  have h := H.cont.fun_sub (M.continuous hp.2.1)
  have h1 := (D.wc.fun_mul (h.fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have h2 := ((D.wc.fun_mul h).fun_mul (M.continuous hv)).integrableOn_compact (μ := volume) isCompact_Icc
  have h3 := (D.wc.fun_mul ((M.continuous hv).fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  apply zero_linear (B := ∫ x in Icc a b, D.w x*V x^2)
  intro t
  have hm := hp.2.2 _ (add_affine hp.2.1 hv t)
  unfold normErr at hm
  have he : (fun x => D.w x*(H.T x-(P x-t*V x))^2) =
      fun x => D.w x*(H.T x-P x)^2 +
        (2*t*(D.w x*(H.T x-P x)*V x) + t^2*(D.w x*V x^2)) := by
    ext x;ring
  have h4 : IntegrableOn (fun x => 2*t*(D.w x*(H.T x-P x)*V x) + t^2*(D.w x*V x^2))
      (Icc a b) volume := (h2.const_mul (2*t)).fun_add (h3.const_mul (t^2))
  rw [he,integral_add h1 h4,
    integral_add (h2.const_mul (2*t)) (h3.const_mul (t^2)),integral_const_mul,integral_const_mul] at hm
  exact (le_add_iff_nonneg_right _).mp hm
theorem square_split (hf : M.affine f) (hg : M.affine g)
    (ho : D.pair (H.T-f) (f-g) = 0) :
    H.normErr g = H.normErr f + D.pair (f-g) (f-g) := by
  have h1 := H.cont.fun_sub (M.continuous hf)
  have h2 := (M.continuous hf).fun_sub (M.continuous hg)
  have hi := (D.wc.fun_mul (h1.fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have hj := D.pair_int h2 h2
  have hk := (D.pair_int h1 h2).const_mul (2:ℝ)
  have hm : IntegrableOn (fun x => D.w x*(H.T x-f x)^2+D.w x*(f x-g x)*(f x-g x))
      (Icc a b) volume := hi.fun_add hj
  have h : H.normErr g = H.normErr f + D.pair (f-g) (f-g) + 2*D.pair (H.T-f) (f-g) := by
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
  obtain ⟨q,hq⟩ := D.gram_surj M (fun j => D.pair H.T (nodeTest M (M.edge j)))
  let P := (Icc a b).piecewise (synth M q) H.T
  have hP (x) (hx : x ∈ Icc a b) : P x = synth M q x := piecewise_eq_of_mem _ _ _ hx
  have ha : M.affine P := by
    intro i hi t ht
    rw [hP _ (M.subset hi (M.blend_mem hi ht)),hP _ (M.node hi.le),
      hP _ (M.node hi),(synth_affine M q) i hi _ ht]
  have hz (j : Fin (n+1)) : D.pair (H.T-P) (nodeTest M (M.edge j)) = 0 := by
    have hh : D.pair (synth M q) (nodeTest M (M.edge j)) = D.pair H.T (nodeTest M (M.edge j)) :=
      congrFun hq j
    have hc : ContinuousOn (nodeTest M (M.edge j)) (Icc a b) := (M.line_cont _).continuousOn
    rw [← sub_self (D.pair H.T (nodeTest M (M.edge j))),← hh]
    conv_rhs => lhs;rw [hh]
    unfold pair
    rw [← integral_sub (D.pair_int H.cont hc) (D.pair_int (M.continuous (synth_affine M q)) hc)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [Pi.sub_apply,hP _ hx];ring
  have ho (f : ℝ → ℝ) (hf : M.affine f) : D.pair (H.T-P) f = 0 := by
    have he := D.synth_pair (f := H.T-P) M (sample M f) (H.cont.sub (M.continuous ha))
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
    exact mul_nonneg (D.wp hx).le (mul_self_nonneg _)
  refine ⟨P,hp,?_⟩
  intro f hf
  have hz' : D.pair (P-f) (P-f) = 0 := by
    linarith only [he f hf.2.1,hp.2.2 _ hf.2.1,hf.2.2 _ ha]
  have heq := D.pair_zero ((M.continuous ha).sub (M.continuous hf.2.1)) hz'
  ext x
  by_cases hx : x ∈ Icc a b
  · exact (sub_eq_zero.mp (show P x-f x = 0 from heq hx)).symm
  rw [hf.1 _ hx,hp.1 _ hx]

end Probe
end Wits.Gaussian.Spline.Off
