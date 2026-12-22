/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinEnds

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

theorem keep_boundary {M : Mesh a b n} (he : E ⊆ {a,b}) (hp : H.pinned E M P)
    (hf : M.affine f) :
    H.pair (H.T-P) f = ∫ x in ends M, H.w x*(H.T x-P x)*M.line (E.indicator f) x := by
  let G := M.line (E.indicator f)
  have h0 := H.pin_normal hp (affine_diff hf (M.line_affine (E.indicator f)))
    (fun x hx => sub_eq_zero.mpr (line_pins he M f hx).symm)
  have h := H.cont.fun_sub (M.continuous hp.2.1)
  have he' : H.pair (H.T-P) f = H.pair (H.T-P) G := by
    apply sub_eq_zero.mp
    unfold pair G
    simp only [Pi.sub_apply]
    rw [← integral_sub (H.pair_int h (M.continuous hf)) (H.pair_int h (M.line_cont (E.indicator f)).continuousOn)]
    simpa only [Pi.sub_apply,mul_sub,G] using h0
  rw [he']
  let k := fun x => H.w x*(H.T x-P x)*G x
  change (∫ x in Icc a b, k x) = ∫ x in ends M, k x
  have hk : ∀ x ∉ ends M, x ∈ Icc a b → k x = 0 := by
    intro x hx hx'
    unfold k G
    rw [line_vanish he hx' hx,mul_zero]
  conv_rhs => rw [← inter_eq_self_of_subset_right (ends_sub M),← setIntegral_indicator (ends_meas M)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  by_cases h' : x ∈ ends M
  · simp [h']
  simp [h',hk x h' hx]
 
theorem endpoint_pair {M : Mesh a b n} (he : E ⊆ {a,b}) (hp : H.pinned E M P)
    (hf : M.affine f) {D R W : ℝ} (hw : ∀ i < n, M.width i ≤ D)
    (hW : 0 ≤ W) (hw' : ∀ x ∈ Icc a b, |H.w x| ≤ W)
    (hr : 0 ≤ R) (hp' : ∀ x ∈ Icc a b, |P x-H.T x| ≤ R)
    (hb : 0 ≤ B) (hf' : ∀ x ∈ Icc a b, |f x| ≤ B) :
    |H.pair (H.T-P) f| ≤ W*R*B*(2*D) := by
  rw [keep_boundary he hp hf,← Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ends_measure hw) (by positivity : 0 ≤ W*R*B))
  apply norm_setIntegral_le_of_norm_le_const
  · exact (measure_mono (ends_sub M)).trans_lt measure_Icc_lt_top
  intro x hx
  have hy := ends_sub M hx
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_sub_comm]
  exact mul_le_mul (mul_le_mul (hw' x hy) (hp' x hy) (abs_nonneg _) hW)
    (line_bounded hb hf' hy E M) (abs_nonneg _) (mul_nonneg hW hr)
end Branch

end Wits.Gaussian.Spline
