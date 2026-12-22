/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveMajor
public import Wits.V13OffBounds
public import Wits.V13OffRow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

def test (y x : ℝ) := H.d x*grad (p.fit H.T) y (H.T x)/p.k^2
def testD (y x : ℝ) := (H.q x*grad (p.fit H.T) y (H.T x) +
    H.d x^2*hess (p.fit H.T) y (H.T x))/p.k^2
def testDD (y x : ℝ) := (H.j x*grad (p.fit H.T) y (H.T x) +
    3*H.d x*H.q x*hess (p.fit H.T) y (H.T x) +
    H.d x^3*jerk (p.fit H.T) y (H.T x))/p.k^2
theorem test_first (y : ℝ) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (H.test y) (H.testD y x) (Icc a b) x := by
  have hd := (grad_deriv (p.fit H.T) y (H.T x)).comp_hasDerivWithinAt x (H.first x hx)
  unfold test testD
  convert ((H.second x hx).mul hd).div_const (p.k^2) using 1
  · rfl
  simp only [Function.comp_apply]
  ring
theorem test_next (y : ℝ) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (H.testD y) (H.testDD y x) (Icc a b) x := by
  have hd := (grad_deriv (p.fit H.T) y (H.T x)).comp_hasDerivWithinAt x (H.first x hx)
  have he := (hess_deriv (p.fit H.T) y (H.T x)).comp_hasDerivWithinAt x (H.first x hx)
  unfold testD testDD
  convert (((H.third x hx).mul hd).add (((H.second x hx).pow 2).mul he)).div_const
    (p.k^2) using 1
  · rfl
  simp only [Function.comp_apply,Pi.pow_apply]
  ring

def perturb (M : Mesh a b n) (y x : ℝ) := (p.k^2/H.d x)*M.line (H.test y) x
theorem perturb_orth (hp : H.projects M P) (y : ℝ) :
    IntegrableOn (fun x => (P x-H.T x)*H.perturb M y x) (Icc a b) p.source ∧
    (∫ x in Icc a b, (P x-H.T x)*H.perturb M y x ∂p.source) = 0 := by
  have hc : ContinuousOn (H.perturb M y) (Icc a b) :=
    (continuousOn_const.div H.dc (fun x h => (H.positive x h).ne')).mul
      (M.line_cont _).continuousOn
  let F := fun x => (P x-H.T x)*H.perturb M y x
  have hi : IntegrableOn F (Icc a b) p.source :=
    (((M.continuous hp.2.1).sub H.cont).mul hc).integrableOn_compact isCompact_Icc
  refine ⟨hi,?_⟩
  have ht := (Gain.to_density (p := p) (hi.integrable_indicator measurableSet_Icc)).2
  rw [integral_indicator measurableSet_Icc] at ht
  change (∫ x in Icc a b, F x ∂p.source) = 0
  rw [← ht]
  have he : (fun x => dens p x * (Icc a b).indicator F x) =
      (Icc a b).indicator (fun x => -(H.w x*(H.T x-P x)*M.line (H.test y) x)) := by
    ext x
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx,F,perturb,w]
      ring
    simp [hx]
  rw [he,integral_indicator measurableSet_Icc,integral_neg,H.normal hp (M.line_affine _),neg_zero]
end Branch

end Wits.Gaussian.Spline.Off
