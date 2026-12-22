/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinEdgeBound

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

theorem pin_orth {E : Set ℝ} (hp : H.pinned E M P) (y : ℝ) :
    IntegrableOn (fun x => (P x-H.T x)*H.perturb M y x) (Icc a b) p.source ∧
    (∫ x in Icc a b, (P x-H.T x)*H.perturb M y x ∂p.source) = -H.pair (H.T-P) (M.line (H.test y)) := by
  have hc : ContinuousOn (H.perturb M y) (Icc a b) :=
    (continuousOn_const.div H.dc (fun x h => (H.positive x h).ne')).mul
      (M.line_cont _).continuousOn
  let F := fun x => (P x-H.T x)*H.perturb M y x
  have hi : IntegrableOn F (Icc a b) p.source :=
    (((M.continuous hp.2.1).sub H.cont).mul hc).integrableOn_compact isCompact_Icc
  refine ⟨hi,?_⟩
  have ht := (Gain.to_density (p := p) (hi.integrable_indicator measurableSet_Icc)).2
  rw [integral_indicator measurableSet_Icc] at ht
  change (∫ x in Icc a b, F x ∂p.source) = -H.pair (H.T-P) (M.line (H.test y))
  rw [← ht]
  have he : (fun x => dens p x * (Icc a b).indicator F x) =
      (Icc a b).indicator (fun x => -(H.w x*(H.T x-P x)*M.line (H.test y) x)) := by
    ext x
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx,F,perturb,w]
      ring
    simp [hx]
  rw [he,integral_indicator measurableSet_Icc,integral_neg]
  rfl
end Branch

end Wits.Gaussian.Spline

