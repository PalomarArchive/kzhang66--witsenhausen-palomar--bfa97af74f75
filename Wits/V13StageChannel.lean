/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageCap
public import Wits.V13PackOriginal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide TableBound Transfer Stage Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
def riskCap (d : ℝ) := d*bell (d/2)*Real.pi+decodeLoss d

theorem channel_any (p : Parameters) (hd : 0 < d) (hS : Measurable S)
    (hiS : Integrable (fun x => (S x-x)^2) p.source)
    (hgrid : ∀ x, S x ∈ Fin.grid d) :
    Admissible p.source S (channel d (1/2)) ∧
    p.cost S (channel d (1/2)) ≤ p.k^2*(∫ x, (S x-x)^2 ∂p.source)+riskCap d := by
  let t : ℝ := 1/2
  let h := channel d t
  have hh := channel_meas d t
  have hm : Measurable (squareErr S h) := ((hS.comp measurable_fst).sub
    (hh.comp ((hS.comp measurable_fst).add measurable_snd))).pow_const 2
  have hi : Integrable (fun q : ℝ × ℝ => 2*q.2^2 + 2*d^2) (p.source.prod noise) := by
    have hw := (integrable_const (μ := p.source) (1:ℝ)).mul_prod
      (((noise_int 2).const_mul 2).add (integrable_const (2*d^2)))
    refine hw.congr (.of_forall fun q => ?_)
    simp only [Pi.add_apply,one_mul]
  have hj : Integrable (squareErr S h) (p.source.prod noise) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,squareErr,abs_of_nonneg (sq_nonneg _)]
    exact channel_bound hd t _ _
  refine ⟨⟨hS,hh,hiS,hj⟩,add_le_add le_rfl ?_⟩
  change (∫ q, squareErr S h q ∂p.source.prod noise) ≤ riskCap d
  rw [integral_prod _ hj]
  apply (integral_mono hj.integral_prod_left (integrable_const (riskCap d)) ?_).trans_eq (by simp)
  intro x
  change R (channel d (1/2)) (S x) ≤ riskCap d
  have hsimpa := channel_cost hd (1/2) (S x)
  simp only [Fin.grid_fixed_point hd (hgrid x)] at hsimpa
  exact hsimpa
end Wits.Gaussian.V13.Expansion
