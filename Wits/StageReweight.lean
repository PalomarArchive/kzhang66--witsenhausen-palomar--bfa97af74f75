/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageCap

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)

def changed (p : Parameters) (t : ℝ) : Parameters :=
  ⟨p.k / exp (t/2),p.σ,div_pos p.hk (Real.exp_pos _),p.hs,p.x⟩
theorem new_D (p : Parameters) (t : ℝ) :
    log (1/(changed p t).k) = log (1/p.k)+t/2 := by
  unfold changed
  simp only [one_div,Real.log_inv,Real.log_div p.hk.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring
theorem new_K (p : Parameters) (t : ℝ) :
    (changed p t).k^2 = p.k^2/exp t := by
  change (p.k/exp (t/2))^2 = _
  rw [div_pow,pow_two (exp _),← Real.exp_add,add_halves]
theorem new_base (p : Parameters) (t : ℝ) :
    baseline (changed p t) = Wits.Broad.mainTerm (8*log coef) (log (1/p.k)+t/2) := by
  rw [baseline,new_D]
  rfl

theorem wide_changed (hp : wideSource P) (t : ℝ) :
    wideSource (fun n => changed (P n) t) := by
  have hg := fast_scale hp
  refine ⟨by
    have h0 := hp.1.div_const (exp (t/2))
    rw [zero_div] at h0
    exact h0,?_⟩
  have ht := hp.2.atTop_mul_const (by norm_num : (0:ℝ)<1/8)
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [hg.eq,hg.large.eventually (eventually_gt_atTop 0),
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hg.large).eventually (eventually_gt_atTop |t|)]
    with n he ha hh
  change |t| < root (P n)^2 at hh
  have hp' : 0 < root (changed (P n) t) := by
    rw [Wide.root,new_D,← he,Real.sqrt_pos]
    linarith [neg_le_abs t,abs_nonneg t]
  have hs : root (changed (P n) t) ≤ 2*root (P n) := by
    rw [Wide.root,new_D,← he]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [le_abs_self t]⟩
  change (P n).σ / (root (P n))^3 * (1/8) ≤ (P n).σ/root (changed (P n) t)^3
  rw [div_mul_div_comm,mul_one]
  apply div_le_div_of_nonneg_left (P n).hs.le (by positivity)
  exact (pow_le_pow_left₀ hp'.le hs 3).trans_eq (by ring)

end Wits.Gaussian.Stage
