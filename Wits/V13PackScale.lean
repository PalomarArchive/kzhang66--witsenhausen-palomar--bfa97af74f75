/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackShift
public import Wits.V13FiniteScaling

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem heat_scale (hd : 0 < d) (ha : 0 < a) (r : ℝ) :
    heat (grid (a*d)) ((a*d)^2/4) r 0 = a^2*heat (grid d) (d^2/4) (r/a) 0 := by
  unfold heat
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [zero_add,zero_add,whole_cell (mul_pos ha hd),whole_cell hd,← scale_point d ha,
    ← mul_assoc,mul_div_cancel₀ _ ha.ne']

theorem M_scaling (p : Parameters) (hd : 0 < d) (ha : 0 < a) :
    M p (a*d) = a^2*heat (grid d) (d^2/4) (p.σ/a) 0 := by
  rw [← cost_as_cap p (mul_pos ha hd),← heat_as_cost,heat_scale hd ha]

theorem M_exact (p : Parameters) (hd : 0 < d) :
    M p d/d^2 = heat (grid 1) (1^2/4) (p.σ/d) 0 := by
  have he := M_scaling p zero_lt_one hd
  rw [mul_one] at he
  rw [he,mul_div_cancel_left₀ _ (by positivity)]

theorem M_ratio (p : Parameters) (hd : 0 < d) (hw : d ≤ w) :
    M p w/w^2 ≤ M p d/d^2 := by
  rw [M_exact p (hd.trans_le hw),M_exact p hd]
  exact more_noise zero_lt_one (by norm_num) (pow_le_pow_left₀
    (div_nonneg p.hs.le (hd.le.trans hw)) (div_le_div_of_nonneg_left p.hs.le hd hw) 2)

theorem scale_sq (p : Parameters) (hd : 0 < d) (ha : 1 ≤ a) :
    M p (a*d) ≤ a^2*M p d := by
  have hw := le_mul_of_one_le_left hd.le ha
  have hh := (div_le_div_iff₀ (pow_pos (hd.trans_le hw) 2) (pow_pos hd 2)).mp (M_ratio p hd hw)
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  convert hh using 1
  ring
end Wits.Gaussian.V13.Fin.Pack
