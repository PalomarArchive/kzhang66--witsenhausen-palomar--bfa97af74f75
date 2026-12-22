/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteWidth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
def fraction (a : ℝ) := 1-5/4*tau a
def step (a : ℝ) := 4*a*fraction a

theorem interval (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    0 < fraction a ∧ fraction a ≤ 1 ∧ 2 < step a ∧ step a ≤ 4*a := by
  obtain ⟨ht,ht',h4⟩ := tau_info ha ha2
  have hf : 3/4 ≤ fraction a := by unfold fraction;linarith
  have hg : fraction a ≤ 1 := by unfold fraction;linarith
  exact ⟨by linarith,hg,by unfold step;nlinarith,
    mul_le_of_le_one_right (by positivity) hg⟩

theorem quarter : 1/4 < TableBound.Q (1/2) := by
  have he : unnorm true (1/2) ≤ 1/2 := by
    have hq : Continuous Quad.shape := by unfold Quad.shape;fun_prop
    have h1 : (∫ x in (0:ℝ)..(1/2), Quad.shape x) ≤
        ∫ _ in (0:ℝ)..(1/2), (1:ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hq.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x _
      rw [Quad.shape,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
    simpa [unnorm] using h1
  rw [Q_area (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he norm_pos.le,factor]

theorem fee_le (k : ℝ) (hk : 0 ≤ k) : C k 1 ≤ 1+16*k := by
  unfold C
  apply add_le_add le_rfl
  apply (div_le_iff₀ (by linarith [quarter] : 0 < TableBound.Q (1/2))).mpr
  linarith only [mul_le_mul_of_nonneg_left quarter.le hk]

theorem decay_step (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    unitFactor * Wide.K a * a^8 ≤ bell (step a/2) := by
  have he : -(2*a^2)+4*log (a^2) ≤ -((step a/2)^2/2) := by
    have hh : -((step a/2)^2/2) = -(2*a^2)+4*log (a^2)+
        log (a^2)*(1-25/8*tau a) := by
      unfold step fraction tau
      generalize log (a^2) = u
      field_simp
      ring
    rw [hh]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [log_floor ha2])
      (by linarith [(tau_info ha ha2).2.1]))
  have hx := Real.exp_le_exp.mpr he
  rw [Real.exp_add,show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log
    (by positivity : 0 < a^2),← pow_mul,show (2*4:ℕ)=8 by decide] at hx
  rw [bell_eq,Quad.shape,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx norm_pos.le
end Wits.Gaussian.V13.Fin
