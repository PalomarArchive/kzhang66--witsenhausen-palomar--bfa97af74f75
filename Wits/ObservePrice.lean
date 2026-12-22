/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveShell

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def coeff (p : Parameters) := outer p + localC p/(2*p.k^2)
def scale (p : Parameters) := localC p * decay p * (2*H p)
theorem coeff_pos (p : Parameters) : 0 < coeff p := by
  have := localC_pos p;have := p.Kpos;unfold coeff outer;positivity
theorem scale_nn (p : Parameters) : 0 ≤ scale p := by
  have hp : 0 < H p := by linarith [H_min p]
  have := localC_pos p;have := decay_nn p;unfold scale;positivity

theorem pay (ht : T ∈ p.canonical) (n : ℕ) {t x : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hx : |x| < (n:ℝ)+1) (u : ℝ) :
    t*bill (p.fit T) u (T x) - coeff p * toll p T x u ≤
    t*localC p*(n+2:ℝ)^5 * Parameters.window T (n+1) ((n+2:ℝ)^5*t) x := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hp := localC_pos p
  have hk := p.Kpos
  have hd : 0 < outer p := by unfold outer;positivity
  have hn := toll_nn ht x u
  by_cases hu : H p*(1+|x|) < |u|
  · apply le_trans _ (mul_nonneg (by positivity)
      (Parameters.window_nn hm (by positivity) _ _))
    rw [sub_nonpos]
    apply le_trans (mul_le_mul_of_nonneg_left (far_bill ht hu) ht0.le)
    apply le_trans (mul_le_of_le_one_left (by positivity) ht1)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn
  let q := (n:ℝ)+2
  have hq : 0 < q := by unfold q;positivity
  have hx' : 1+|x| ≤ q := by unfold q;linarith
  have hs := shift_bound p.Kpos (by positivity : 0 < q^5*t) (Remote.canonical_policy ht).opt x u
  have h1 : |u-T x| ≤ Parameters.window T (n+1) (q^5*t) x + toll p T x u/(2*p.k^2*(q^5*t)) := by
    rw [Parameters.window,indicator_of_mem
      (show x ∈ Icc (-((n:ℝ)+1)) (n+1) from abs_le.mp hx.le)]
    exact hs
  have h2 := mul_le_mul_of_nonneg_left ((near_bill ht hx' (le_of_not_gt hu)).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))) ht0.le
  have he : t*(localC p*q^5*(toll p T x u/(2*p.k^2*(q^5*t)))) =
      localC p/(2*p.k^2)*toll p T x u := by field_simp
  rw [mul_add (localC p*q^5),mul_add t,he] at h2
  change _ ≤ t*localC p*q^5 * Parameters.window T (n+1) (q^5*t) x
  unfold coeff
  linarith only [h2,mul_nonneg hd.le hn]

end Wits.Gaussian.Observe
