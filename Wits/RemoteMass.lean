/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteTilt
public import Wits.CellMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
theorem quadratic_wins {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ r : ℝ in atTop, b*r + c < a*r^2 := by
  filter_upwards [eventually_gt_atTop ((|b|+|c|)/a),eventually_ge_atTop 1] with r hr hr1
  have h := (div_lt_iff₀ ha).mp hr
  have hr0 : 0 < r := by linarith
  linarith only [mul_lt_mul_of_pos_right h hr0,
    mul_le_mul_of_nonneg_right (le_abs_self b) hr0.le,le_abs_self c,
    le_mul_of_one_le_right (abs_nonneg c) hr1]

theorem unit_mass (p : Parameters) {r : ℝ} (hr : 0 ≤ r) :
    p.maxDensity * Real.exp (-rate p*(r+1)^2/2) ≤ p.source.real (Ico r (r+1)) := by
  let v : ℝ≥0 := ⟨p.σ^2,sq_nonneg _⟩
  let c := p.maxDensity * Real.exp (-rate p*(r+1)^2/2)
  have hi : Continuous (gaussianPDFReal 0 v) := by unfold gaussianPDFReal;fun_prop
  have hle : r ≤ r+1 := by linarith
  have he : (∫ _ in r..r+1, c) = c := by simp
  change c ≤ _
  rw [source,Quad.cell_integral p.Vpos hle,← he]
  apply intervalIntegral.integral_mono_on hle intervalIntegrable_const (hi.intervalIntegrable _ _)
  intro x hx
  simp only [c,gaussianPDFReal,v,NNReal.coe_mk,sub_zero,maxDensity,rate]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hp := p.hs
  have hh := pow_le_pow_left₀ (hr.trans hx.1) hx.2 2
  field_simp
  change -(r+1)^2 ≤ -(p.σ^2*x^2 / p.σ^2)
  rw [mul_div_cancel_left₀ _ (by positivity : p.σ^2 ≠ 0)]
  exact neg_le_neg hh

theorem mass_dominates (p : Parameters) {t : ℝ} (ht : rate p < t) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, Real.exp (-t*r^2/2)*C < p.source.real (Ico r (r+1)) := by
  have hs := p.hs
  have hp : 0 < p.maxDensity := by unfold maxDensity;positivity
  have ha : 0 < (t-rate p)/2 := by linarith
  filter_upwards [eventually_ge_atTop 0,
    quadratic_wins ha (rate p) (Real.log (|C|+1)-Real.log p.maxDensity+rate p/2)] with r hr hh
  apply lt_of_lt_of_le _ (unit_mass p hr)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show C ≤ |C|+1 by linarith [le_abs_self C]) (Real.exp_pos _).le)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' (by positivity),
    Real.log_exp,Real.log_exp]
  linarith only [hh]

theorem budget_use (p : Parameters) {t : ℝ} (ht : rate p < t) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ rate p < w*t := by
  have hp := rate_pos p
  obtain ⟨w,hw,hw'⟩ := exists_between
    (show rate p / t < 1 from (div_lt_one (hp.trans ht)).mpr ht)
  exact ⟨w,lt_trans (div_pos hp (hp.trans ht)) hw,hw',(div_lt_iff₀ (hp.trans ht)).mp hw⟩
end Wits.Gaussian.Remote
