/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveModel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

theorem within_length (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) : |x-y| ≤ |b-a| := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [uIcc_of_ge h] at hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem analytic (z : ℝ) : AnalyticAt ℝ (R (p.fit H.T)) z := by
  obtain ⟨B,hB,hc,hg⟩ := H.post_bound
  exact risk_analytic hc hB hg z
theorem curvature (hx : x ∈ Icc a b) :
    2*p.k^2 + deriv (deriv (R (p.fit H.T))) (H.T x) = 2*p.k^2/H.d x := by
  have hh := (H.analytic (H.T x)).deriv.differentiableAt.hasDerivAt
  have hd := (((H.first x hx).sub (hasDerivAt_id' x).hasDerivWithinAt).const_mul
    (2*p.k^2)).add (hh.comp_hasDerivWithinAt x (H.first x hx))
  have h0 : HasDerivWithinAt (fun z => 2*p.k^2*(H.T z-z)+deriv (R (p.fit H.T)) (H.T z))
      0 (Icc a b) x := (hasDerivWithinAt_const x _ (0:ℝ)).congr_of_mem H.stat hx
  have hu := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc H.ab _ hx) hd h0
  rw [eq_div_iff (H.positive x hx).ne']
  linarith

theorem row_rem {C : ℝ} (hc : 0 ≤ C)
    (hc' : ∀ u ∈ Icc (-B) B, |deriv (deriv (deriv (R (p.fit H.T)))) u| ≤ C)
    (hx : x ∈ Icc a b) (ht : |H.T x| ≤ B) (hv : |v| ≤ B) :
    |row (p.k^2) (R (p.fit H.T)) x v - row (p.k^2) (R (p.fit H.T)) x (H.T x)
      - (p.k^2/H.d x)*(H.T x-v)^2| ≤ C*|v-H.T x|^3 := by
  have hh := quadratic_jet (convex_uIcc (H.T x) v) (fun _ _ ha hb => within_length ha hb)
    (fun z _ => (H.analytic z).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun z _ => (H.analytic z).deriv.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun z _ => (H.analytic z).deriv.deriv.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun z hz => hc' z (uIcc_subset_Icc (abs_le.mp ht) (abs_le.mp hv) hz))
    hc left_mem_uIcc right_mem_uIcc
  have h1 := congrArg (fun y => y*(v-H.T x)) (H.stat x hx)
  have h2 := congrArg (fun y => y*(v-H.T x)^2) (H.curvature hx)
  simp only [show 2*p.k^2/H.d x = 2*(p.k^2/H.d x) by ring] at h2
  convert hh using 2
  unfold row
  linear_combination h1 + h2 / 2
end Branch

end Wits.Gaussian.Spline
