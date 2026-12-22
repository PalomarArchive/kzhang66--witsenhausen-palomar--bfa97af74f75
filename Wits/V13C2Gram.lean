/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Bilinear
public import Wits.V13OffNeighbours

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

def entry (D : Branch p a b) (M : Mesh a b n) (i : ℕ) (s t : Bool) :=
  avg fun z => D.w (M.atZ i z)*(side s z*side t z)
def determinant (D : Branch p a b) (M : Mesh a b n) (i : ℕ) :=
  entry D M i false false * entry D M i true true -
    entry D M i false true * entry D M i true false

theorem entry_cont {M : Mesh a b n} (hi : i < n) (s t : Bool) :
    ContinuousOn (fun z => D.w (M.atZ i z)*(side s z*side t z)) zone :=
  (pull M hi D.wc).mul ((side_cont s).continuousOn.mul (side_cont t).continuousOn)

theorem entry_mean (s t : Bool) :
    avg (fun z => side s z*side t z) = if s=t then (1:ℝ)/3 else 1/6 := by
  have hh := mass 1 one_pos
  cases s <;> cases t <;> simp only [side,Bool.false_eq_true,↓reduceIte,reduceCtorEq,avg]
  · simpa only [sq] using hh.2.1
  · simpa only [mul_comm] using hh.2.2
  · exact hh.2.2
  · simpa only [sq] using hh.1

namespace Zoom
variable (Z : D.Zoom M r x)
include Z
theorem entry_limit (s t : Bool) :
    Tendsto (fun n => entry D (M n) (r n) s t) atTop
      (𝓝 (D.w x*(if s=t then (1:ℝ)/3 else 1/6))) := by
  have hh : avg (fun z => D.w x*(side s z*side t z)) =
      D.w x*(if s=t then (1:ℝ)/3 else 1/6) := by
    rw [avg,intervalIntegral.integral_const_mul,←avg,entry_mean]
  rw [← hh]
  apply avg_limit (fun n => entry_cont (D := D) (M := M n) (Z.index n) s t)
    (continuousOn_const.mul ((side_cont s).continuousOn.mul (side_cont t).continuousOn))
  intro k hk z hz y _ hy
  exact ((Z.sub hk).at_z D.wc hz).mul ((((side_cont s).mul (side_cont t)).tendsto y).comp hy)

theorem determinant_limit :
    Tendsto (fun n => determinant D (M n) (r n)) atTop (𝓝 ((D.w x)^2/12)) := by
  have hh := ((entry_limit Z false false).mul (entry_limit Z true true)).sub
    ((entry_limit Z false true).mul (entry_limit Z true false))
  simp only [reduceCtorEq,↓reduceIte] at hh
  convert hh using 2
  · rfl
  ring
end Zoom

theorem invertible (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n)) :
    ∀ᶠ n in atTop, ∀ i < L n, 0 < determinant D (M n) i := by
  apply all_cells hl hg
  intro k i x _ Z
  have := D.wp Z.base
  exact (Zoom.determinant_limit Z).eventually_const_lt (by positivity)
end Probe
end Wits.Gaussian.Spline.Off
