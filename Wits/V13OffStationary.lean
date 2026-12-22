/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Bilinear

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem specialization (H : Branch p a b) (hs : ∀ x ∈ Icc a b, H.slope x = 0) :
    (∀ x ∈ Icc a b, H.linDD x = 0 ∧ H.quad x = H.w x ∧ H.offCoeff x = H.coeff x) ∧
    (∫ x in Icc a b, H.offCoeff x) = ∫ x in Icc a b, H.coeff x := by
  have zero {f g : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
      (hz : ∀ x ∈ Icc a b, f x = 0) : ∀ x ∈ Icc a b, g x = 0 := by
    intro x hx
    have h0 : HasDerivWithinAt f 0 (Icc a b) x :=
      (hasDerivWithinAt_const x _ (0:ℝ)).congr_of_mem hz hx
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc H.ab _ hx) (hd x hx) h0
  have hd := zero (g := H.slopeD) (fun _ hx => H.slope_first hx) hs
  have hl (x) (hx : x ∈ Icc a b) : H.lin x = 0 := by simp [lin,hs x hx]
  have hj := zero H.lin_smooth.second (zero H.lin_smooth.first hl)
  have hq (x) (hx : x ∈ Icc a b) : H.quad x = H.w x := by
    have he := hd x hx
    unfold slopeD at he
    unfold quad w
    rw [eq_div_iff (H.positive x hx).ne']
    linear_combination (dens p x/2)*he
  have hc (x) (hx : x ∈ Icc a b) : H.offCoeff x = H.coeff x := by
    simp [offCoeff,coeff,hj _ hx,hq _ hx]
  exact ⟨fun x hx => ⟨hj x hx,hq x hx,hc x hx⟩,setIntegral_congr_fun measurableSet_Icc hc⟩

def linearTest (H : Branch p a b) : Probe H := ⟨H.lin,H.linD,H.linDD,H.lin_smooth⟩

theorem linear_projection {N : Mesh a b n} {Q : ℝ → ℝ}
    (hp : H.projects N P) (hq : H.linearTest.projects N Q) :
    (∫ x in Icc a b, dens p x*H.slope x*(P x-H.T x)) =
      -(∫ x in Icc a b, H.w x*(H.T x-P x)*(H.lin x-Q x)) := by
  have hl : ContinuousOn H.lin (Icc a b) := fun x hx => (H.lin_smooth.first x hx).continuousWithinAt
  have h := H.wc.fun_mul (H.cont.fun_sub (N.continuous hp.2.1))
  have hi := (h.fun_mul hl).integrableOn_compact (μ := volume) isCompact_Icc
  have hj := (h.fun_mul (N.continuous hq.2.1)).integrableOn_compact (μ := volume) isCompact_Icc
  simp_rw [mul_sub (H.w _*(_-_)) (H.lin _) (Q _)]
  rw [integral_sub hi hj,H.normal hp hq.2.1,sub_zero,←integral_neg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have he : H.w x*H.lin x = dens p x*H.slope x := by
    rw [H.lin_def hx,mul_div_cancel₀ _ (H.wp hx).ne']
  linear_combination (H.T x-P x)*he
end Branch
end Wits.Gaussian.Spline.Off
