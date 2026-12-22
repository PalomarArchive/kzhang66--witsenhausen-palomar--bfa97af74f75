/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteUpper
public import Wits.V13FiniteSlack

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem grid_nn (w : ℝ) : (grid w).Nonempty := ⟨_,⟨0,rfl⟩⟩
theorem grid_zero (w : ℝ) : (0:ℝ) ∈ grid w := ⟨0,by simp⟩

theorem whole_cell (hw : 0 < w) (x : ℝ) :
    W (grid w) (w^2/4) x = (lattice w (1/2) x-x)^2 := by
  unfold W
  rw [if_pos (grid_nn _),nearest hw,sq_abs]
  apply min_eq_left
  have hh := pow_le_pow_left₀ (abs_nonneg _) (half_width hw (1/2) x) 2
  rwa [sq_abs,div_pow,show (2:ℝ)^2=4 by norm_num] at hh

theorem cost_as_cap (p : Parameters) (hw : 0 < w) :
    (∫ x, W (grid w) (w^2/4) x ∂p.source) = M p w := by
  unfold M
  simp_rw [whole_cell hw,nearest hw,sq_abs]

theorem center_membership (w x : ℝ) : lattice w (1/2) x ∈ grid w :=
  ⟨⌊x/w+1/2⌋,by unfold lattice; ring⟩

theorem near_best (hw : 0 < w) (hv : v ∈ grid w) (x : ℝ) :
    |lattice w (1/2) x-x| ≤ |x-v| := by
  rw [← nearest hw,← Real.dist_eq]
  exact infDist_le_dist_of_mem hv

theorem grid_fixed_point (hw : 0 < w) (hv : v ∈ grid w) : lattice w (1/2) v = v := by
  have he := near_best hw hv v
  rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at he
  exact he
end Wits.Gaussian.V13.Fin
