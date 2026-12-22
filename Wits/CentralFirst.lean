/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
open Trace
variable {p : Parameters} {T : ℝ → ℝ}

theorem price_pair {x a b : ℝ} (p : Parameters) (T : ℝ → ℝ)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) (ha : a^2 ≤ x^2) (hb : b^2 ≤ x^2)
    (hcost : 0.274 ≤ (Remote.score p T (p.fit T) a+Remote.score p T (p.fit T) b)/2) :
    2*0.274*lo x ≤ bill p T a+bill p T b := by
  have hx := lo_density hs hs' ha
  have hy := lo_density hs hs' hb
  by_cases hn : 0 ≤ lo x
  · unfold bill
    linarith only [mul_le_mul_of_nonneg_right hx (nonnegative p T a),
      mul_le_mul_of_nonneg_right hy (nonnegative p T b),mul_le_mul_of_nonneg_left hcost hn]
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hn)).trans
    (add_nonneg (mul_nonneg (gaussianPDFReal_nonneg ..) (nonnegative _ _ _))
      (mul_nonneg (gaussianPDFReal_nonneg ..) (nonnegative _ _ _)))

theorem four_lower (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (hj : ∀ r ∈ Ioo (-5.4:ℝ) 5.4, T r-leftSignal T r ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (2.7:ℝ) 5.4) : 4*0.274*lo x ≤ four (bill p T) x := by
  have h (a : ℝ) (ha : -5.4 ≤ a) (hb : a < 0) :
      0.274 ≤ (Remote.score p T (p.fit T) a+Remote.score p T (p.fit T) (a+5.4))/2 := by
    apply full_pair ht hk hk'
    intro c hc
    exact hj c ⟨ha.trans_lt hc.1,by linarith [hc.2]⟩
  have h1 := h (-x) (by linarith [hx.2]) (by linarith [hx.1])
  have h2 := h (x-5.4) (by linarith [hx.1]) (by linarith [hx.2])
  rw [show -x+5.4 = 5.4-x by ring] at h1
  rw [sub_add_cancel] at h2
  have ha : (5.4-x)^2 ≤ x^2 := by linarith [hx.1]
  have hb : (x-5.4)^2 ≤ x^2 := by linarith [hx.1]
  unfold four
  linarith only [price_pair p T hs hs' (neg_sq x).le ha h1,price_pair p T hs hs' hb le_rfl h2]

theorem first_dichotomy (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) :
    (∃ r ∈ Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r) ∨ 0.615*0.274 < p.optimum := by
  by_cases h : ∃ r ∈ Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r
  · exact .inl h
  right
  push_neg at h
  have hc := bill_cont ht
  have hc' : Continuous (four (bill p T)) := by unfold four;fun_prop
  have he : (∫ x in (2.7:ℝ)..5.4, 4*0.274*lo x) ≤
      ∫ x in (2.7:ℝ)..5.4, four (bill p T) x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      ((continuous_const.mul lo_cont).intervalIntegrable _ _) (hc'.intervalIntegrable _ _)
    exact fun _ hx => four_lower ht hk hk' hs hs' h hx
  rw [intervalIntegral.integral_const_mul,integral_four _ hc] at he
  linarith only [he,paired_mass,local_debit ht (by norm_num : (-5.4:ℝ) ≤ 5.4)]

theorem first_jump (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) (hc : p.optimum < 0.167754) :
    ∃ r ∈ Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r :=
  (first_dichotomy ht hk hk' hs hs').resolve_right (by linarith)

end Wits.Gaussian.Central
