/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackOffset

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem center_exact (hd : 0 < d) (hx : |x| ≤ d/2) : infDist x (grid d) = |x| := by
  refine le_antisymm (by simpa [Real.dist_eq] using
    (infDist_le_dist_of_mem (x := x) (grid_zero d))) ((le_infDist (grid_nn _)).mpr ?_)
  intro u hu
  rw [Real.dist_eq]
  by_cases h : u = 0
  · simp [h]
  have hh := grid_apart hd _ hu _ (grid_zero d) h
  rw [sub_zero] at hh
  have ht := abs_sub_le u x 0
  rw [sub_zero,sub_zero,abs_sub_comm u x] at ht
  linarith

theorem retain (p : Parameters) (ha : 0 < a) (hs : p.σ ≤ 1) (z : ℝ) :
    p.σ^2*(z^2-over (2*a) z/4) ≤ W (grid (4*a)) ((4*a)^2/4) (0+p.σ*z) := by
  have hp := p.hs
  have hn := W_nn (show 0 ≤ (4*a)^2/4 by positivity) (grid (4*a)) (0+p.σ*z)
  have ht : 0 ≤ outside (2*a) z := indicator_nonneg (fun x _ => sq_nonneg x) _
  have hv : 0 ≤ outside (2*a) (-z) := indicator_nonneg (fun x _ => sq_nonneg x) _
  by_cases hi : 2*a ≤ z
  · apply le_trans _ hn
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    unfold over
    rw [show outside (2*a) z = z^2 from indicator_of_mem (mem_Ici.mpr hi) _]
    linarith
  by_cases hj : 2*a ≤ -z
  · apply le_trans _ hn
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    unfold over
    rw [show outside (2*a) (-z) = (-z)^2 from indicator_of_mem (mem_Ici.mpr hj) _]
    linarith
  have hu : |p.σ*z| ≤ 4*a/2 := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg z) hs).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [zero_add,W,if_pos (grid_nn _),center_exact (by positivity) hu]
  have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
  apply le_min
  · rw [sq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_left (by unfold over;linarith) (sq_nonneg _)
  · rw [div_pow,sq_abs,mul_pow] at hb
    norm_num at hb
    exact (mul_le_mul_of_nonneg_left (by unfold over;linarith : z^2-over (2*a) z/4 ≤ z^2)
      (sq_nonneg _)).trans hb
end Wits.Gaussian.V13.Fin.Pack
