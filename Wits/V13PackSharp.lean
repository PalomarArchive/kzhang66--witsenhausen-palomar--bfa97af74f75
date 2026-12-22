/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackPaper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem sharp_upper (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    M p (width a) ≤ (1+tau a)*M p (4*a) := by
  have h0 : 0 < 4*a := by positivity
  have hh := scale_sq p h0 ((one_le_div h0).2 (width_floor ha ha2))
  rwa [div_mul_cancel₀ _ h0.ne',width_shape ha ha2] at hh

theorem sharp_lower (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) :
    (loss a)^2 * M p (4*a) ≤ M p (sep a) := by
  obtain ⟨hh,h1,hd,_⟩ := choices ha ha2
  have hw : 0 < sep a := by linarith
  have ht := scale_sq p hw (show 1 ≤ 1/loss a from (one_le_div hh).mpr h1)
  rw [show 1/loss a*sep a = 4*a by unfold sep;field_simp] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ loss a^2)).trans_eq
  rw [← mul_assoc,← mul_pow,show loss a * (1/loss a) = 1 by field_simp,one_pow,one_mul]

theorem sharp_constant (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k)) :
    (1-4*tau a)*(1+16*p.k^2) ≤ (loss a)^2 := by
  have hz := tax ha ha2
  rw [Wide.scale p.hk he] at hz
  have ht := (tau_info ha ha2).1
  unfold loss
  nlinarith [sq_nonneg (tau a),mul_nonneg ht.le p.Kpos.le]

theorem sharp_compare (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k)) :
    (1-4*tau a)*M p (4*a) ≤ M p (sep a)/C (p.k^2) 1 := by
  have hk := p.Kpos
  obtain ⟨ht,h1,_⟩ := tau_info ha ha2
  have hc : 0 < C (p.k^2) 1 := by linarith [fee_one hk (by norm_num : (0:ℝ)<1)]
  have hle : (1-4*tau a)*C (p.k^2) 1 ≤ loss a ^ 2 :=
    (mul_le_mul_of_nonneg_left (fee_le _ hk.le) (by linarith : 0 ≤ 1-4*tau a)).trans
      (sharp_constant ha ha2 he)
  rw [le_div_iff₀ hc,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hle (M_pos p (by positivity)).le).trans (sharp_lower p ha ha2)
end Wits.Gaussian.V13.Fin.Pack
