/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
variable {p : Parameters} {S h : ℝ → ℝ}

theorem charged {a b q D : ℝ} (hq : 0 ≤ q) (hd : q ≤ dens p a) (hd' : q ≤ dens p b)
    (he : D ≤ (Remote.score p S (p.fit S) a+Remote.score p S (p.fit S) b)/2) :
    2*D*q ≤ bill p S a+bill p S b := by
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left he hq,
    mul_le_mul_of_nonneg_right hd (nonnegative p S a),
    mul_le_mul_of_nonneg_right hd' (nonnegative p S b)]

theorem cheap_pair (ha : Admissible p.source S h) (hc : Continuous S)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) (hu : p.cost S (p.fit S) ≤ 0.17) :
    ∃ x ∈ Ioo (-6:ℝ) 0, (Remote.score p S (p.fit S) x+
      Remote.score p S (p.fit S) (x+6))/2 < 0.27 := by
  by_contra! hn
  have hm : Continuous (bill p S) := bill_smooth ha hc
  have hm' : Continuous (strip (bill p S)) := by unfold strip;fun_prop
  have hl : (∫ x in (3:ℝ)..6, 4*0.27*lo x) ≤
      ∫ x in (3:ℝ)..6, strip (bill p S) x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      ((continuous_const.fun_mul lo_cont).intervalIntegrable _ _) (hm'.intervalIntegrable _ _)
    intro x hx
    have hw : 0 ≤ lo x := by
      let t := x^2/(2*4.998^2)
      have ht : 0 ≤ t := by unfold t;positivity
      have ht' : t ≤ 1 := by
        unfold t;rw [div_le_iff₀ (by norm_num)]
        exact (pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le 2).trans (by norm_num)
      apply mul_nonneg (by norm_num : (0:ℝ) ≤ 0.3989/5.002)
      change 0 ≤ 1-t+t^2/2-t^3/6
      nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg t)]
    have ha' := hn (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hb' := hn (x-6) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [show -x+6 = 6-x by ring] at ha'
    rw [sub_add_cancel] at hb'
    have hh : (6-x)^2 ≤ x^2 := by linarith [hx.1]
    have hh' : (x-6)^2 ≤ x^2 := by linarith [hx.1]
    unfold strip
    linarith only [charged hw (lo_density hs hs' (neg_sq x).le) (lo_density hs hs' hh) ha',
      charged hw (lo_density hs hs' hh') (lo_density hs hs' le_rfl) hb']
  rw [intervalIntegral.integral_const_mul,integral_strip _ hm] at hl
  linarith only [hl,hu,local_cost ha,strip_mass]

theorem expensive_chord (ha : Admissible p.source S h)
    (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002) {x : ℝ}
    (hx : (Remote.score p S (p.fit S) x+Remote.score p S (p.fit S) (x+6))/2 < 0.27) :
    let a := S x
    let b := S (x+6)
    let f := R (p.fit S)
    a < b ∧ 0.45 < (∫ u in a..b, f u) - (b-a)*((f a+f b)/2+p.k^2*(b-a)^2/6) := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hi := (signal_moment p.source_moment.1 ha).2.1
  obtain ⟨hk1,hk2⟩ := rect_weights hk hk'
  let a := S x
  let b := S (x+6)
  let f := R (p.fit S)
  have hr : 0 ≤ (f a+f b)/2 := div_nonneg (add_nonneg (R_nn _ _) (R_nn _ _)) (by norm_num)
  have he : (f a+f b)/2+p.k^2*((b-a)-6)^2/4 < 0.27 := by
    unfold Remote.score row at hx
    unfold f a b
    linarith only [hx,pair_effort (sq_nonneg p.k) x (S x) 6 (S (x+6)-S x)]
  have hab : a < b := by
    by_contra! h'
    have hh : 36 ≤ ((b-a)-6)^2 := by nlinarith
    linarith only [he,hr,mul_le_mul hk1.le hh (by norm_num) (by positivity)]
  have hni : 0 ≤ ∫ u in a..b, f u := intervalIntegral.integral_nonneg_of_forall hab.le (R_nn _)
  have he' := response (post_cont _) (Real.sqrt_nonneg _) (post_growth hi) hab
  exact ⟨hab,(gain_pair hr hni he' hk1.le hk2.le he).2⟩

end Wits.Gaussian.Gain
