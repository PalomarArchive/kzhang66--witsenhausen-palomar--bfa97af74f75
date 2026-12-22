/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Polynomial

@[expose] public section
/- Exact implications from the analytic bounds in Appendices A and E.
   The symbol I is the risk integral on the signal interval. -/
open Wits.Poly
noncomputable section
namespace Wits
set_option maxHeartbeats 600000
variable {a b d K r t c I : ℝ}

theorem rect_weights {k : ℝ} (h : 0.1998 ≤ k) (h' : k ≤ 0.2002) :
    0.00998 < k^2/4 ∧ k^2 < 0.040081 := by
  constructor <;> nlinarith

theorem pair_effort (hk : 0 ≤ K) (x v t d : ℝ) :
    K*(d-t)^2/4 ≤ (K*(v-x)^2 + K*(v+d-(x+t))^2)/2 := by
  nlinarith [mul_nonneg hk (sq_nonneg (2*(v-x)+d-t))]

theorem curvature_square (z e : ℝ) :
    -4*z^2/(z^2+0.4) ≤ 4*z*e + (z^2+0.4)*e^2 := by
  apply (div_le_iff₀ (by positivity : 0 < z^2+(0.4:ℝ))).mpr
  nlinarith [sq_nonneg ((z^2+0.4)*e + 2*z)]

theorem gap_kernel {v l u : ℝ} (h : 0 ≤ r) (hd : -1.4*r ≤ d) (hl : l ≤ v) (hu : v ≤ u) :
    -((v-l)*(u-v)/2)*d ≤ 0.175*(u-l)^2*r := by
  have he := mul_le_mul_of_nonneg_left hd
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) (by norm_num : (0:ℝ) ≤ 2))
  nlinarith [mul_nonneg (sq_nonneg (2*v-l-u)) h]

theorem response_lower (hd : 0 < d) (hr : 0 ≤ r) (hi : 0 ≤ I)
    (hresp : d - 2*Real.sqrt r ≤ Real.sqrt (d*I)) (ha : 0 < a)
    (hk : K ≤ 0.040081) (hp : r < p t c d) (hg : 4*p t c d < d^2)
    (hc : OK t c a b d) :
    d*(r+K*d^2/6)+b < a*I := by
  have hp0 := hr.trans hp.le
  have hs := Real.sq_sqrt hp0
  have hs' : 0 < d - 2*Real.sqrt (p t c d) := by
    apply sub_pos.mpr
    by_contra! h
    nlinarith [mul_self_le_mul_self hd.le h]
  have hb : 4*a*d*Real.sqrt (p t c d) < B t c a b d := by
    by_contra! h
    have he : (4*a*d*Real.sqrt (p t c d))^2 = 16*a^2*d^2*p t c d := by
      rw [mul_pow,hs]; ring
    have hP := hc.2
    unfold P at hP
    linarith [pow_le_pow_left₀ hc.1.le h 2]
  unfold B at hb
  have hstrict : w t c d * d^2 + b*d < a*(d-2*Real.sqrt (p t c d))^2 := by
    nlinarith [congrArg (fun z => a*z) hs]
  have hle : d-2*Real.sqrt (p t c d) ≤ Real.sqrt (d*I) := by
    linarith [Real.sqrt_le_sqrt hp.le]
  have hsq := pow_le_pow_left₀ hs'.le hle 2
  rw [Real.sq_sqrt (mul_nonneg hd.le hi)] at hsq
  have hw : r + K*d^2/6 ≤ w t c d := by
    unfold w
    linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg d)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith [mul_le_mul_of_nonneg_left hsq ha.le, mul_le_mul_of_nonneg_right hw (sq_nonneg d)]

theorem central_pair (hd : 0 < d) (hr : 0 ≤ r) (hi : 0 ≤ I)
    (hresp : d-2*Real.sqrt r ≤ Real.sqrt (d*I))
    (hgap : (33/40)*I ≤ d*(r+K*d^2/6))
    (hl : 0.00998 ≤ K/4) (hu : K ≤ 0.040081) :
    0.274 ≤ r + K*(d-5.4)^2/4 := by
  by_contra! hn
  have hp : r < p (27/5) (137/500) d := by
    unfold p
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (d-5.4))]
  obtain ⟨_,hg,hc⟩ := central_cert d (hr.trans_lt hp)
  linarith [response_lower hd hr hi hresp (by norm_num : (0:ℝ)<33/40) hu hp hg hc]

theorem half_pair (hd : 0 < d) (hr : 0 ≤ r) (hi : 0 ≤ I) (ht : t ≤ 6)
    (hresp : d-2*Real.sqrt r ≤ Real.sqrt (d*I))
    (hgap : (153/160)*I ≤ d*(r+K*d^2/6))
    (hl : 0.00998 ≤ K/4) (hu : K ≤ 0.040081) :
    0.0081*t^2 ≤ r + K*(d-t)^2/4 := by
  by_contra! hn
  have hp' : r < 0.0081*t^2 - 0.00998*(d-t)^2 := by
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (d-t))]
  rcases le_total d 1.25 with hs|hs
  · have h1 : r ≤ 0.044*d^2 := by
      nlinarith [sq_nonneg (94*t-499*d),sq_nonneg d]
    have h2 : 2*Real.sqrt r ≤ 0.42*d := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [Real.sq_sqrt hr,sq_nonneg d]
    have h3 : r+K*d^2/6 ≤ 0.08 := by
      nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg d)]
    have h4 : I ≤ 0.09*d := by linarith [mul_le_mul_of_nonneg_left h3 hd.le]
    have h5 : Real.sqrt (d*I) ≤ 0.3*d := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hd.le]
    linarith
  · have hp : r < p 6 (729/2500) d := by
      unfold p
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),sq_nonneg (t-6)]
    obtain ⟨_,hg,hc⟩ := half_cert d (hr.trans_lt hp)
    linarith [response_lower hd hr hi hresp (by norm_num : (0:ℝ)<153/160) hu hp hg hc]

theorem gain_pair (hr : 0 ≤ r) (hi : 0 ≤ I)
    (hresp : d-2*Real.sqrt r ≤ Real.sqrt (d*I))
    (hl : 0.00998 ≤ K/4) (hu : K ≤ 0.040081) (he : r+K*(d-6)^2/4 < 0.27) :
    0 < d ∧ 0.45 < I - d*(r+K*d^2/6) := by
  have hp : r < p 6 (27/100) d := by
    unfold p
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (d-6))]
  obtain ⟨hd,hg,hc⟩ := gain_cert d (hr.trans_lt hp)
  exact ⟨hd, by linarith [response_lower hd hr hi hresp (by norm_num : (0:ℝ)<1) hu hp hg hc]⟩

theorem jumps_arithmetic :
    ((0.13535024:ℝ)+0.03226958)*5.002/4.998 < 0.167754 ∧
    (0.167754:ℝ) < 0.615*0.274 ∧
    (0.167754:ℝ) < 0.994*0.16895064 ∧
    (0.17:ℝ) < 0.63*0.27 ∧
    (0.017:ℝ) < 0.038*0.45 ∧
    (0.994:ℝ) < 5/5.002*(1-162*(1/4.998^2-1/5^2)) := by norm_num

theorem gain_floor {J Jstar L : ℝ} (hL : 0 ≤ L) (h0 : Jstar < 0.167754)
    (h1 : J ≤ 0.17 → 0.038*0.45 ≤ (J-Jstar)*(1+L)) :
    min 0.002 (0.017/(1+L)) ≤ J-Jstar := by
  rcases le_total J 0.17 with h|h
  · exact (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr (by linarith [h1 h]))
  · exact (min_le_left _ _).trans (by linarith)

end Wits
