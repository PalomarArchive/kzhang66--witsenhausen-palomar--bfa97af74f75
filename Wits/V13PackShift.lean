/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackResult

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem grid_apart (hd : 0 < d) : Apart (grid d) d := by
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ h
  have hmn : m ≠ n := by rintro rfl; exact h rfl
  have hh : (1:ℤ) ≤ |m-n| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hmn)
    omega
  have hj : (1:ℝ) ≤ |(m:ℝ)-n| := by exact_mod_cast hh
  rw [← mul_sub,abs_mul,abs_of_pos hd]
  exact le_mul_of_one_le_right hd.le hj

theorem shift_order (hd : 0 < d) (hc : 0 ≤ c) (r : ℝ)
    (hxy : infDist y (grid d) ≤ infDist x (grid d)) :
    heat (grid d) c r y ≤ heat (grid d) c r x := by
  apply dominate hd (grid_apart hd) hc r
  intro u hu
  rw [← Real.dist_eq]
  exact hxy.trans (infDist_le_dist_of_mem hu)

theorem best (hd : 0 < d) (hc : 0 ≤ c) (r x : ℝ) :
    heat (grid d) c r 0 ≤ heat (grid d) c r x := by
  apply shift_order hd hc
  rw [infDist_zero_of_mem (grid_zero _)]
  exact infDist_nonneg

theorem more_noise (hd : 0 < d) (hc : 0 ≤ c) (hx : x^2 ≤ y^2) :
    heat (grid d) c x 0 ≤ heat (grid d) c y 0 := by
  let a := √(y^2-x^2)
  have he : y^2 = a^2+x^2 := by unfold a;rw [Real.sq_sqrt (sub_nonneg.mpr hx)];ring
  rw [← semigroup _ hc a x y 0 he]
  have hi : Integrable (fun z => heat (grid d) c x (0+a*z)) noise :=
    heat_int _ hc _ (by fun_prop)
  simpa using integral_mono (μ := noise) (integrable_const (heat (grid d) c x 0)) hi
    (fun z => best hd hc _ _)

theorem M_noise {q : Parameters} (hd : 0 < d) (hs : p.σ ≤ q.σ) :
    M p d ≤ M q d := by
  rw [← cost_as_cap p hd,← cost_as_cap q hd,← heat_as_cost,← heat_as_cost]
  exact more_noise hd (by positivity) (pow_le_pow_left₀ p.hs.le hs 2)
end Wits.Gaussian.V13.Fin.Pack
