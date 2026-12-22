/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteMoment
public import Wits.V13FiniteNoise
public import Wits.V13FiniteClipSize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (log exp)
theorem price_ratio {j v : ℝ} (p : Parameters) (hw : 0 < w)
    (hh : j/p.k^2 ≤ v*M p w) : j/(p.k^2*M p w) ≤ v := by
  rw [← div_div,div_le_iff₀ (M_pos p hw)]
  exact hh

theorem upper (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = log (1/p.k)) :
    p.optimum/(p.k^2*M p (4*a)) ≤ 1+2*tau a := by
  have ht := (tau_info ha ha2).1
  have hw : 0 < width a := lt_of_lt_of_le (by positivity) (width_floor ha ha2)
  have hu := finite_upper p hw
  apply price_ratio p (by positivity)
  rcases le_total (p.σ^2) 3 with hs|hs
  · exact (le_min_iff.mp hu).1.trans (narrow p ha ha2 hs)
  have hn := (noise_price ha ha2 he).trans (small_numeric ha ha2)
  apply (le_min_iff.mp hu).2.trans
  apply (add_le_add (width_cost p ha ha2) hn).trans
  linarith only [ht,mul_le_mul_of_nonneg_left (wide p ha ha2 hs) ht.le]

def finite_signal (p : Parameters) (a : ℝ) :=
  if p.σ ≤ 1 then fun _ : ℝ => (0:ℝ)
  else send (width a) (size p (width a) (tau a)*width a)

theorem clipped (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = log (1/p.k)) :
    let S := finite_signal p a
    Admissible p.source S S ∧ p.cost S S/(p.k^2*M p (4*a)) ≤ 1+3*tau a := by
  have ht := (tau_info ha ha2).1
  have hw : 0 < width a := lt_of_lt_of_le (by positivity) (width_floor ha ha2)
  unfold finite_signal
  by_cases hs : p.σ ≤ 1
  · simp only [if_pos hs]
    refine ⟨p.zero_policy.1,price_ratio p (by positivity) ?_⟩
    rw [p.zero_policy.2,mul_div_cancel_left₀ _ p.Kpos.ne']
    exact (narrow p ha ha2 (by nlinarith [p.hs])).trans (mul_le_mul_of_nonneg_right
      (by unfold tau at *;linarith) (M_pos p (by positivity)).le)
  simp only [if_neg hs]
  obtain ⟨had,hcost⟩ := finite_price p hw ht
  refine ⟨had,price_ratio p (by positivity) (hcost.trans ?_)⟩
  have hn := (noise_price ha ha2 he).trans (small_numeric ha ha2)
  apply (add_le_add (add_le_add (width_cost p ha ha2) le_rfl) hn).trans
  linarith only [ht,mul_le_mul_of_nonneg_left (medium p ha ha2 (le_of_not_ge hs)) ht.le]

theorem eq_4_2_upper (p : Parameters) (hD : 16 ≤ Real.log (1/p.k)) :
    let D := Real.log (1/p.k)
    p.optimum/(p.k^2*M p (4*√D)) ≤ 1+2*(Real.log D/D) ∧
    (let S := finite_signal p (√D)
     Admissible p.source S S ∧ p.cost S S/(p.k^2*M p (4*√D)) ≤ 1+3*(Real.log D/D)) := by
  intro D
  have hd : 0 < D := by unfold D;linarith
  have he : (√D)^2 = Real.log (1/p.k) := Real.sq_sqrt hd.le
  have hh : 16 ≤ (√D)^2 := he.symm ▸ hD
  have h1 := upper (Real.sqrt_pos.mpr hd) hh he
  have h2 := clipped (Real.sqrt_pos.mpr hd) hh he
  have hf : tau (√D) = log D/D := by unfold tau;rw [Real.sq_sqrt hd.le]
  rw [hf] at h1 h2
  exact ⟨h1,h2⟩
end Wits.Gaussian.V13.Fin
