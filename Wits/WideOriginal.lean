/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem sigma_regime (hs : Tendsto (fun n => (P n).σ) atTop atTop)
    (hk : ∀ n, (P n).k = 1/(P n).σ) : broad P := by
  have hl : Tendsto (fun n => (P n).k) atTop (𝓝 0) :=
    (hs.const_div_atTop 1).congr (fun n => (hk n).symm)
  refine ⟨hl,tendsto_atTop.mpr fun c => ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp hs).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog, ((small_log.comp hs).const_mul c).eventually
    (gt_mem_nhds (show c*0 < 1 by simp))] with n hn hu
  change 1 ≤ Real.log (P n).σ at hn
  change c * (Real.log (P n).σ/(P n).σ) < 1 at hu
  rw [root,hk,one_div_one_div]
  have hx : 0 < Real.log (P n).σ := zero_lt_one.trans_le hn
  have he : √(Real.log (P n).σ) ≤ Real.log (P n).σ := Real.sqrt_le_iff.mpr
    ⟨hx.le,by nlinarith⟩
  rw [le_div_iff₀ (by positivity)]
  rw [← mul_div_assoc,div_lt_iff₀ (P n).hs] at hu
  rcases le_total 0 c with h|h
  · exact (mul_le_mul_of_nonneg_left he h).trans (by linarith)
  exact (mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)).trans (P n).hs.le

theorem original_scaling (hs : Tendsto (fun n => (P n).σ) atTop atTop)
    (hk : ∀ n, (P n).k = 1/(P n).σ) :
    Tendsto (fun n => (P n).optimum / (4*Real.log (P n).σ/(3*(P n).σ^2))) atTop (𝓝 1) := by
  choose T ht using fun n => Gain.canonical_exists (P n)
  have hh := ((theorem_3_3 (sigma_regime hs hk) ht).1).div_const (4/3)
  rw [div_self (by norm_num : (4:ℝ)/3 ≠ 0)] at hh
  apply hh.congr
  intro n
  rw [hk,one_div_one_div]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul,inv_pow]
  ring

end Wits.Gaussian.Wide
