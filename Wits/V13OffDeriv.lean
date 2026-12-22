/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffRow
public import Wits.V13OffSmooth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

variable (H : Branch p a b)
def risk2 (x : ℝ) := deriv (deriv (R (p.fit H.T))) (H.T x)
def risk3 (x : ℝ) := deriv (deriv (deriv (R (p.fit H.T)))) (H.T x)
def quad (x : ℝ) := dens p x*((2*p.k^2+H.risk2 x)/2)
def slope (x : ℝ) := 2*p.k^2*(H.T x-x)+deriv (R (p.fit H.T)) (H.T x)
def slopeD (x : ℝ) := 2*p.k^2*(H.d x-1)+H.risk2 x*H.d x
def slopeDD (x : ℝ) := 2*p.k^2*H.q x+((H.risk3 x*H.d x)*H.d x+H.risk2 x*H.q x)
def lin (x : ℝ) := H.d x*H.slope x/p.k^2
def linD (x : ℝ) := (H.q x*H.slope x+H.d x*H.slopeD x)/p.k^2
def linDD (x : ℝ) := ((H.j x*H.slope x+H.q x*H.slopeD x)+
    (H.q x*H.slopeD x+H.d x*H.slopeDD x))/p.k^2

theorem slope_row (x : ℝ) : HasDerivAt (row (p.k^2) (R (p.fit H.T)) x)
    (H.slope x) (H.T x) := by
  convert ((((hasDerivAt_id' (H.T x)).sub_const x).pow 2).const_mul (p.k^2)).add
    (H.analytic (H.T x)).differentiableAt.hasDerivAt using 1
  · rfl
  unfold slope;ring

theorem slope_first (hx : x ∈ Icc a b) :
    HasDerivWithinAt H.slope (H.slopeD x) (Icc a b) x := by
  have hr := (H.analytic (H.T x)).deriv.differentiableAt.hasDerivAt
  exact (((H.first x hx).sub (hasDerivAt_id' x).hasDerivWithinAt).const_mul (2*p.k^2)).add
    (hr.comp_hasDerivWithinAt x (H.first x hx))

theorem slope_next (hx : x ∈ Icc a b) :
    HasDerivWithinAt H.slopeD (H.slopeDD x) (Icc a b) x := by
  have hr := (H.analytic (H.T x)).deriv.deriv.differentiableAt.hasDerivAt
  exact (((H.second x hx).sub_const 1).const_mul (2*p.k^2)).add
    ((hr.comp_hasDerivWithinAt x (H.first x hx)).mul (H.second x hx))

theorem risk2_cont : ContinuousOn H.risk2 (Icc a b) := by
  have hc : Continuous (deriv (deriv (R (p.fit H.T)))) :=
    continuous_iff_continuousAt.mpr (fun z => (H.analytic z).deriv.deriv.continuousAt)
  exact hc.comp_continuousOn H.cont

theorem quad_cont : ContinuousOn H.quad (Icc a b) :=
  (Fine.d_cont p).continuousOn.mul ((continuousOn_const.add H.risk2_cont).div_const 2)

theorem lin_smooth : Smooth a b H.lin H.linD H.linDD := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_⟩
  · exact ((H.second x hx).mul (H.slope_first hx)).div_const (p.k^2)
  · exact (((H.third x hx).mul (H.slope_first hx)).add
      ((H.second x hx).mul (H.slope_next hx))).div_const (p.k^2)
  have hc : Continuous (deriv (deriv (deriv (R (p.fit H.T))))) :=
    continuous_iff_continuousAt.mpr (fun z => (H.analytic z).deriv.deriv.deriv.continuousAt)
  have h3 : ContinuousOn H.risk3 (Icc a b) := hc.comp_continuousOn H.cont
  have hs : ContinuousOn H.slope (Icc a b) := fun x hx => (H.slope_first hx).continuousWithinAt
  have hd : ContinuousOn H.slopeD (Icc a b) := fun x hx => (H.slope_next hx).continuousWithinAt
  have he : ContinuousOn H.slopeDD (Icc a b) := (continuousOn_const.mul H.qc).add
    (((h3.mul H.dc).mul H.dc).add (H.risk2_cont.mul H.qc))
  exact (((H.last.mul hs).add (H.qc.mul hd)).add ((H.qc.mul hd).add (H.dc.mul he))).div_const _

theorem lin_def (hx : x ∈ Icc a b) : H.lin x = dens p x*H.slope x/H.w x := by
  unfold lin w
  have := H.positive x hx
  have := Fine.d_pos p x
  have := p.Kpos
  field_simp
end Branch
end Wits.Gaussian.Spline.Off
