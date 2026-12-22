/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffMixed
public import Wits.V13OffBounds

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

theorem expansion (H : Branch p a b) {C : ℝ} (hc : 0 ≤ C)
    (hc' : ∀ u ∈ Icc (-B) B, |deriv (deriv (deriv (R (p.fit H.T)))) u| ≤ C)
    (ht : |H.T x| ≤ B) (hv : |v| ≤ B) :
    |row (p.k^2) (R (p.fit H.T)) x v - row (p.k^2) (R (p.fit H.T)) x (H.T x)
      - (((2*p.k^2+H.risk2 x)/2)*(H.T x-v)^2-(H.T x-v)*H.slope x)| ≤ C*|v-H.T x|^3 := by
  have hh := quadratic_jet (convex_uIcc (H.T x) v) (fun _ _ ha hb => within_length ha hb)
    (fun z _ => (H.analytic z).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun z _ => (H.analytic z).deriv.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun z _ => (H.analytic z).deriv.deriv.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun z hz => hc' z (uIcc_subset_Icc (abs_le.mp ht) (abs_le.mp hv) hz))
    hc left_mem_uIcc right_mem_uIcc
  convert hh using 2
  unfold row risk2 slope
  ring

theorem approx_eq (H : Branch p a b) (hx : x ∈ Icc a b) (P : ℝ → ℝ) :
    H.approx P x = dens p x*(((2*p.k^2+H.risk2 x)/2)*(H.T x-P x)^2-
      (H.T x-P x)*H.slope x) := by
  have he : H.w x*H.lin x = dens p x*H.slope x := by
    rw [H.lin_def hx,mul_div_cancel₀ _ (H.wp hx).ne']
  unfold approx quad
  linear_combination -(H.T x-P x)*he

theorem cost_estimate {M : Mesh a b n} (hp : H.projects M P)
    (hb : H.Bounds B n P) {C : ℝ} (hc : 0 < C)
    (hc' : ∀ u ∈ Icc (-B) B, |deriv (deriv (deriv (R (p.fit H.T)))) u| ≤ C) :
    |p.cost P (p.fit H.T)-p.cost H.T (p.fit H.T)-H.total P| ≤
      (p.maxDensity*C*B^3*volume.real (Icc a b))/(n:ℝ)^6 := by
  have hi := (H.approx_cont hp.2.1).integrableOn_compact (μ := volume) isCompact_Icc
  obtain ⟨hj,he⟩ := H.row_cost hp
  have hh : ‖∫ x in Icc a b, H.priceRow P x - H.approx P x‖ ≤
      p.maxDensity*(C*(B/(n:ℝ)^2)^3)*volume.real (Icc a b) := by
    apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    intro x hx
    rw [Real.norm_eq_abs,priceRow,H.approx_eq hx,←mul_sub,abs_mul]
    have hr := (H.expansion hc.le hc' (hb.orig x hx) (hb.proj x hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb.err x hx) 3) hc.le)
    exact mul_le_mul (Gain.density_cap p x) hr (abs_nonneg _) p.maxDensity_nn
  rw [integral_sub hj.integrableOn hi,Real.norm_eq_abs,he] at hh
  apply hh.trans_eq
  rw [div_pow,← pow_mul,show (2*3:ℕ) = 6 by decide]
  ring
end Branch
end Wits.Gaussian.Spline.Off
