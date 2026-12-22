/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpExterior

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

theorem dist_le_bill (ht : T ∈ p.canonical) (i : Bool) (u v : ℝ) :
    dist2 i (p.fit T) u v ≤ Observe.bill (p.fit T) u v := by
  have hc : Continuous (p.fit T) := by
    letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    exact post_cont _
  let m := 2*p.σ+|u|+|v|
  have hi : Integrable (fun z => (1+128*m^4+8*z^4)*(u-v)^2) noise :=
    ((integrable_const _).add ((Transfer.noise_int 4).const_mul 8)).mul_const _
  have hj : Integrable (err (p.fit T) u v) noise := by
    apply hi.mono' (show Measurable (err (p.fit T) u v) from by unfold err;fun_prop).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ err (p.fit T) u v z from
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact joint_est ht (by unfold m;linarith [abs_nonneg u,abs_nonneg v] : 2*p.σ ≤ m)
      (by unfold m;linarith [p.hs,abs_nonneg v]) (by unfold m;linarith [p.hs,abs_nonneg u]) z
  exact integral_mono_of_nonneg (.of_forall fun _ => (loss_min ..).1) hj
    (.of_forall fun _ => (loss_min ..).2)

theorem small_signals (ht : T ∈ p.canonical) {m : ℝ} (hm : 2*p.σ ≤ m) (_hb : 0 < b)
    (i : Bool) (hu : |u| ≤ m) (hv : |v| ≤ m) (he : |u-v| < b/(25+128*m^4)) :
    dist2 i (p.fit T) u v ≤ b*|u-v| := by
  apply le_trans ((dist_le_bill ht i u v).trans (bill_est ht hm hu hv))
  rw [←sq_abs, sq, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity)).mp he).le

def span (p : Parameters) (N : ℕ) := 4*(N+1:ℝ)+4*p.σ
def bounds (p : Parameters) (N : ℕ) := H p*(1+(N:ℝ))
theorem span_bound (p : Parameters) (N : ℕ) : 2*p.σ ≤ bounds p N := by
  have h : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  unfold bounds H
  nlinarith [p.hs,mul_nonneg p.hs.le h]

theorem small_debit (ht : T ∈ p.canonical) (i : Bool) {N : ℕ} {t : ℝ}
    (ht0 : 0 < t) (hb : 0 < b) (hb' : b ≤ 2*p.k^2) (hx : |x| ≤ N)
    (hu : |u| ≤ bounds p N) (hv : |T x| ≤ bounds p N)
    (he : |u-T x| < b/(25+128*(bounds p N)^4)) :
    t*dist2 i (p.fit T) u (T x)-toll p T x u ≤ b*t*Parameters.window T N t x := by
  have h1 := small_signals ht (span_bound p N) hb i hu hv he
  have h2 : |u-T x| ≤ Parameters.window T N t x + toll p T x u/(2*p.k^2*t) := by
    rw [Parameters.window,indicator_of_mem (show x ∈ Icc (-(N:ℝ)) (N:ℝ) from abs_le.mp hx)]
    exact shift_bound p.Kpos ht0 (Remote.canonical_policy ht).opt x u
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hb.le)) ht0.le
  have hk := p.Kpos
  have h4 : t*(b*(toll p T x u/(2*p.k^2*t))) ≤ toll p T x u := by
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg ht0.le (toll_nn ht x u))]
  linarith only [h3,h4]

end Wits.Gaussian.Sharp
