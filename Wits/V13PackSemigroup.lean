/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackHeat

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem semigroup (P : Set ℝ) (hc : 0 ≤ c) (a b r x : ℝ) (he : r^2 = a^2+b^2) :
    (∫ z, heat P c b (x+a*z) ∂noise) = heat P c r x := by
  have hi : Integrable (fun z : ℝ × ℝ => W P c (x+(a*z.1+b*z.2))) (noise.prod noise) :=
    W_int (by fun_prop) hc _
  have hm : Measurable (fun u : ℝ => W P c (x+u)) :=
    (W_cont P c).measurable.comp (measurable_const.add measurable_id)
  have hh := congrArg (fun μ : Measure ℝ => ∫ u, W P c (x+u) ∂μ) (combine a b r he)
  try dsimp only at hh
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable,
    integral_map (by fun_prop) hm.aestronglyMeasurable,integral_prod _ hi] at hh
  unfold heat
  simp only [add_assoc]
  exact hh

theorem symmetric (P : Set ℝ) (hc : 0 ≤ c) (a b r x : ℝ) (he : r^2 = a^2+b^2) :
    (∫ z, heat P c b (x+a*z)+heat P c b (x-a*z) ∂noise) = 2*heat P c r x := by
  have hi : Integrable (fun z => heat P c b (x+a*z)) noise := heat_int _ hc _ (by fun_prop)
  have hj : Integrable (fun z => heat P c b (x-a*z)) noise := heat_int _ hc _ (by fun_prop)
  have hm : Measurable (fun z => heat P c b (x+a*z)) :=
    (heat_cont _ hc _).measurable.comp (by fun_prop)
  have hh := Remote.reflect_int 1 hm
  simp only [mul_neg,← sub_eq_add_neg] at hh
  rw [integral_add hi hj]
  change (∫ z, heat P c b (x-a*z) ∂noise) = (∫ z, heat P c b (x+a*z) ∂noise) at hh
  rw [hh,semigroup _ hc _ _ _ _ he,two_mul]
end Wits.Gaussian.V13.Fin.Pack
