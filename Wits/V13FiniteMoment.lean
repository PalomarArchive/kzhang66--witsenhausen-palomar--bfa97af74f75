/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteCos
public import Wits.V13FiniteLog

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem pay (p : Parameters) (hw : 0 < w) :
    p.σ^2 ≤ (1+p.σ^2*((2*Real.pi/w)^2/2))*M p w := by
  let b := (2*Real.pi/w)^2/2
  have hp := p.hs
  have hb : 0 < b := by unfold b; positivity
  have hh := cosine_bound p hw
  rw [show p.σ^2*(2*Real.pi/w)^2/2 = p.σ^2*b by unfold b;ring,
      Real.exp_neg] at hh
  have he : (1+p.σ^2*b)*(Real.exp (p.σ^2*b))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _),add_comm]
    exact Real.add_one_le_exp _
  have ht : 1 - (Real.exp (p.σ^2*b))⁻¹ ≤ b * M p w := hh
  apply le_of_mul_le_mul_left _ hb
  change b*p.σ^2 ≤ b*((1+p.σ^2*b)*M p w)
  linarith only [he,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+p.σ^2*b)]

theorem M_pos (p : Parameters) (hw : 0 < w) : 0 < M p w := by
  have hp := p.hs
  exact pos_of_mul_pos_right ((by positivity : 0 < p.σ^2).trans_le (pay p hw)) (by positivity)

theorem price_floor (p : Parameters) (ha : 0 < a) :
    p.σ^2 ≤ (1+p.σ^2*(10/(8*a^2)))*M p (4*a) := by
  have hw : 0 < 4*a := by positivity
  apply (pay p hw).trans
  apply mul_le_mul_of_nonneg_right _ (M_pos p hw).le
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hp : Real.pi^2 < 10 := by nlinarith [Real.pi_pos,Real.pi_lt_d20]
  rw [show (2*Real.pi/(4*a))^2/2 = Real.pi^2/(8*a^2) by field_simp;ring]
  exact div_le_div_of_nonneg_right hp.le (by positivity)

theorem narrow (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) (hs : p.σ^2 ≤ 3) :
    p.σ^2 ≤ (1+2*(Real.log (a^2)/a^2))*M p (4*a) := by
  apply (price_floor p ha).trans
  apply mul_le_mul_of_nonneg_right _ (M_pos p (by positivity)).le
  apply add_le_add le_rfl
  rw [show p.σ^2*(10/(8*a^2)) = (p.σ^2*10/8)/a^2 by ring,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [log_floor ha2]) (sq_nonneg _)

theorem wide (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) (hs : 3 ≤ p.σ^2) :
    2 ≤ M p (4*a) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+p.σ^2*(10/(8*a^2)) by positivity)
  apply le_trans _ (price_floor p ha)
  have he : 10/(8*a^2) ≤ 1/12 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg p.σ)]

theorem medium (p : Parameters) (ha : 0 < a) (ha2 : 16 ≤ a^2) (hs : 1 ≤ p.σ) :
    0.92 ≤ M p (4*a) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+p.σ^2*(10/(8*a^2)) by positivity)
  apply le_trans _ (price_floor p ha)
  have he : 10/(8*a^2) ≤ 1/12 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg p.σ),one_le_pow₀ (n := 2) hs]
end Wits.Gaussian.V13.Fin
