/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteFloor

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem tail_ge (hd : 2 ≤ d) : bell (d/2) ≤ d*TableBound.Q (d/2) := by
  have hh := mills_lower (d/2)
  have hs : 1+(d/2)^2 ≤ d^2/2 := by nlinarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < d/2)
  exact hh.trans ((mul_le_mul_of_nonneg_right hs (Q_nn _)).trans_eq (by ring))

theorem tail_gt (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    Wide.K a*(step a)^2 < TableBound.Q (step a/2) := by
  obtain ⟨_,_,hd,h4⟩ := interval ha ha2
  have ht : 0 < step a := by linarith
  have hk : 0 < Wide.K a := Real.exp_pos _
  have hc : 0.3 < unitFactor := by
    have hh := normal_box.1
    norm_num [prec,cLow] at hh
    linarith
  have hu : 64 < unitFactor*a^5 := by
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (tau_info ha ha2).2.2 5
    linarith only [hv,mul_lt_mul_of_pos_right hc (by positivity : 0 < a^5)]
  apply lt_of_mul_lt_mul_left _ ht.le
  calc
    _ = Wide.K a*(step a)^3 := by ring
    _ ≤ Wide.K a*(4*a)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h4 3) hk.le
    _ < unitFactor*Wide.K a*a^8 := by
      linarith only [mul_lt_mul_of_pos_right hu (by positivity : 0 < Wide.K a*a^3)]
    _ ≤ bell (step a/2) := decay_step ha ha2
    _ ≤ _ := tail_ge hd.le

theorem shrink (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    (fraction a)^3 * M p (4*a) ≤ M p (step a) := by
  obtain ⟨hh,h1,hd,_⟩ := interval ha ha2
  have hw : 0 < step a := by linarith
  have ht := scale_bound p hw (show 1 ≤ 1/fraction a from (one_le_div hh).mpr h1)
  rw [show 1/fraction a*step a = 4*a by unfold step;field_simp] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ fraction a^3)).trans_eq
  rw [← mul_assoc,← mul_pow,show fraction a * (1/fraction a) = 1 by field_simp,one_pow,one_mul]
end Wits.Gaussian.V13.Fin
