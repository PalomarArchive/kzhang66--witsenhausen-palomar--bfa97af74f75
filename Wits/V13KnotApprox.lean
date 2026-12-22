/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotOverlay

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

open Wits.Grid

def line (d : ℚ × ℚ) (x : ℝ) := (d.1:ℝ)*x+d.2
def angle (v : ℝ) (n : ℕ) : ℚ × ℚ := (1/((n:ℚ)+1),down n v)

theorem angle_pos (v : ℝ) (n : ℕ) : 0 < (angle v n).1 := by
  simp only [angle];positivity

theorem angle_limit (v x : ℝ) : Tendsto (fun n => line (angle v n) x) atTop (𝓝 v) := by
  have hh := (mesh_zero.mul_const x).add (down_limit tendsto_id (tendsto_const_nhds (x := v)))
  simp only [line,angle]
  push_cast
  simpa [mesh] using hh

theorem angle_sq (v x : ℝ) (n : ℕ) :
    (line (angle v n) x)^2 ≤ 2*(x^2+(|v|+1)^2) := by
  let c := |v|+1
  have hh : |line (angle v n) x| ≤ |x|+c := by
    simp only [line,angle]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    apply add_le_add _ (round_bd n v)
    apply mul_le_of_le_one_left (abs_nonneg _)
    push_cast
    rw [abs_of_pos (by positivity)]
    exact div_le_self (by norm_num) (by simp)
  have hv := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hv
  unfold c at hv
  linarith [sq_nonneg (|x|-(|v|+1)),sq_abs x]

theorem line_ok (p : Parameters) (d : ℚ × ℚ) : Signal p (line d) := by
  have hx : MemLp (fun x : ℝ => x) 2 p.source :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr p.source_moment.1
  have hc : MemLp (fun _ : ℝ => (d.2:ℝ)) 2 p.source := memLp_const _
  have hm : Measurable (line d) := by unfold line;fun_prop
  exact ⟨hm,(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp ((hx.const_mul _).add hc)⟩

theorem risk_upper (hg : ∀ y, |g y| ≤ 2*|y|+b) (v : ℝ) :
    R g v ≤ 40*(v^2+1+b^2) := by
  have hi := ((integrable_const (v^2)).add unit_second.1).add (integrable_const (b^2))
  have he : R g v ≤ ∫ z, 40*(v^2+z^2+b^2) ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul _)
      (.of_forall fun z => recv_growth (hg (v+z)))
  rw [integral_const_mul,integral_add
    (show Integrable (fun z => v^2+z^2) (gaussianReal 0 1) from (integrable_const _).add unit_second.1)
    (integrable_const _),integral_add (integrable_const _) unit_second.1,unit_second.2] at he
  simpa using he

def roof (p : Parameters) (v b x : ℝ) :=
  (4*p.k^2+80)*(x^2+(|v|+1)^2)+(2*p.k^2*x^2+40*(1+b^2))
theorem angle_roof (hg : ∀ y, |p.fit A y| ≤ 2*|y|+b) (v x : ℝ) (n : ℕ) :
    ‖bill p A x (line (angle v n) x)‖ ≤ roof p v b x := by
  have ht := angle_sq v x n
  let u := line (angle v n) x
  have hi : (u-x)^2 ≤ 4*(x^2+(|v|+1)^2)+2*x^2 := by
    unfold u;linarith [sq_nonneg (line (angle v n) x+x)]
  have hn : 0 ≤ bill p A x u := add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,bill,row,roof]
  unfold u at hi
  linarith only [risk_upper hg (line (angle v n) x),ht,mul_le_mul_of_nonneg_left hi p.Kpos.le]
end Knots

end Wits.Gaussian.V13
