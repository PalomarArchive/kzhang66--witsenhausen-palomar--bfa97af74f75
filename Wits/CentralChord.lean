/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralMean
public import Wits.CentralBridge

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
open Dual
variable {K g a b : ℝ} {h T : ℝ → ℝ}

theorem under_line (hk : 0 < K) (ht : ∀ x, Opt K (R h) x (T x))
    {v A B : ℝ} (hab : a < b) (hv : v ∈ Icc a b)
    (ha : H K (R h) a = A+B*a) (hb : H K (R h) b = A+B*b)
    (he : bic K (R h) v = H K (R h) v) :
    H K (R h) v ≤ A+B*v := by
  rw [← he]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have h1 := dual_le hk ht x a
  have h2 := dual_le hk ht x b
  rw [ha] at h1
  rw [hb] at h2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  unfold line at *
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hv.1)]

theorem integrate_chord {μ : Measure ℝ} (hab : a < b)
    (ha : supports μ a) (hb : supports μ b)
    (hsize : ∀ l w, a ≤ l → w ≤ b → boundedGap μ l w → w-l ≤ g)
    (hk : 0.03992 ≤ K) (ht : ∀ x, Opt K (R h) x (T x))
    (hct : ∀ v, supports μ v → bic K (R h) v = H K (R h) v)
    {C : ℝ} (hc : Continuous h) (hC : 0 ≤ C) (hbound : ∀ y, |h y| ≤ 2*|y|+C) :
    (1-0.175*g^2)*(∫ u in a..b, R h u) ≤ (b-a)*((R h a+R h b)/2+K*(b-a)^2/6) := by
  let B := (H K (R h) b-H K (R h) a)/(b-a)
  let A := H K (R h) a-B*a
  have h1 : H K (R h) a = A+B*a := by unfold A;ring
  have h2 : H K (R h) b = A+B*b := by
    have hB : B*(b-a) = H K (R h) b-H K (R h) a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    unfold A;linarith
  let E := fun v => H K (R h) v-(A+B*v)
  let D := fun v => 2*K*v+deriv (R h) v-B
  let Y := fun v => 2*K+deriv (deriv (R h)) v
  let G := fun v => K*v^3/3+(1-0.175*g^2)*(∫ u in a..v, R h u) - (A*v+B*v^2/2)
  have hr := risk_smooth hc hC hbound
  have he (v) : HasDerivAt E (D v) v := by
    unfold E D H
    convert (((((hasDerivAt_id' v).pow 2).const_mul K).add (hr v).hasDerivAt).sub
      (((hasDerivAt_id' v).const_mul B).const_add A)) using 1
    ring
  have hd (v) : HasDerivAt D (Y v) v := by
    unfold D Y
    convert ((((hasDerivAt_id' v).const_mul (2*K)).add
      (risk_second hc hC hbound v).differentiableAt.hasDerivAt).sub_const B) using 1
    ring
  have hg (v) : HasDerivAt G (E v-0.175*g^2*R h v) v := by
    unfold G E H
    convert (((((hasDerivAt_id' v).pow 3).const_mul K).div_const 3).add
      ((primitive hr.continuous a v).const_mul (1-0.175*g^2))).sub
      (((hasDerivAt_id' v).const_mul A).add ((((hasDerivAt_id' v).pow 2).const_mul B).div_const 2)) using 1
    ring
  have hs : ∀ v ∈ Icc a b, supports μ v → E v ≤ 0 :=
    fun v hv hv' => sub_nonpos.mpr (under_line (by linarith : 0 < K) ht hab hv h1 h2 (hct v hv'))
  have hy (v) : -1.4*R h v ≤ Y v := by
    unfold Y;linarith only [curvature hc hC hbound hk v]
  have hall := all_gaps hab ha hb hs hsize hg he hd (R_nn h) hy
  simp only [G,intervalIntegral.integral_same,mul_zero,add_zero] at hall
  unfold H at h1 h2
  linear_combination hall - (b-a)/2*h1 - (b-a)/2*h2

end Wits.Gaussian.Central
