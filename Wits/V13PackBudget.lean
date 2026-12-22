/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackIdentity
public import Wits.V13PackOffset

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem fee_budget (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k)) :
    C (p.k^2) 1*(1+2*tau a) ≤ (loss a)^2 + 6*tau a := by
  have hz := tax ha ha2
  rw [Wide.scale p.hk he] at hz
  obtain ⟨ht,h₁,_⟩ := tau_info ha ha2
  apply (mul_le_mul_of_nonneg_right (fee_le _ p.Kpos.le)
    (show 0 ≤ 1+2*tau a by positivity)).trans
  unfold loss
  nlinarith [sq_nonneg (tau a)]

theorem budget {T : ℝ → ℝ} (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k))
    (ht : Admissible p.source T (p.fit T)) (ho : p.cost T (p.fit T) = p.optimum) :
    (∫ x, excess p T (sep a) x (T x) ∂p.source) + B p T/p.k^2 +
      ((∫ x, charge p T (sep a) x ∂p.source) - M p (sep a)) ≤ 12*tau a*M p (4*a) ∧
    12*tau a*M p (4*a) ≤ 16*Real.log (a^2) := by
  have hM := M_pos p (show 0 < 4*a by positivity)
  constructor
  · obtain ⟨h₁,h₂,h₃⟩ := nonnegative ha ha2 he ht
    have hi := (identity ht (sep a)).2
    rw [ho,mul_div_assoc,mul_div_assoc,show B p T/(2*p.k^2) = (B p T/p.k^2)/2 by
      rw [div_div,mul_comm _ (2:ℝ)]] at hi
    have hc := fee_one p.Kpos (show (0:ℝ)<1 by norm_num)
    have hu := upper ha ha2 he
    rw [← div_div,div_le_iff₀ hM] at hu
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ C (p.k^2) 1 by linarith)
    have hf := mul_le_mul_of_nonneg_right (fee_budget ha ha2 he) hM.le
    linarith only [hi,h₁,h₃,hu',hf,sharp_lower p ha ha2,
      mul_le_mul_of_nonneg_right hc h₂]
  apply (mul_le_mul_of_nonneg_left (M_le p (show 0 < 4*a by positivity))
    (show 0 ≤ 12*tau a by have := (tau_info ha ha2).1;positivity)).trans_eq
  unfold tau
  field_simp
  ring
end Wits.Gaussian.V13.Fin.Pack
