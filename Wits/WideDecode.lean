/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideAverage
public import Wits.WideErr
public import Wits.ResolutionTail

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def outside (b : ℝ) := (Ici b).indicator (fun z => z^2)
def over (b z : ℝ) := 4*(outside b z + outside b (-z))
def decodeLoss (b : ℝ) := 8*(b*bell b+TableBound.Q b)

theorem outside_int (b : ℝ) : Integrable (outside b) noise ∧
    (∫ z, outside b z ∂noise) = b*bell b+TableBound.Q b := by
  refine ⟨(noise_int 2).indicator measurableSet_Ici,?_⟩
  have h := Resolution.tail_two b
  rw [integral_sub (noise_int 2).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_one] at h
  unfold outside
  rw [integral_indicator measurableSet_Ici,TableBound.Q]
  linarith

theorem over_int (b : ℝ) : Integrable (over b) noise ∧ (∫ z, over b z ∂noise) = decodeLoss b := by
  obtain ⟨hi,he⟩ := outside_int b
  have hm : Measurable (outside b) := (measurable_id.pow_const 2).indicator measurableSet_Ici
  have hj : Integrable (fun x => outside b (-x)) noise := by
    have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable).mp (by rwa [hx])
  refine ⟨(hi.add hj).const_mul _,?_⟩
  have hf : (∫ x, outside b (-x) ∂noise) = b*bell b+TableBound.Q b := (Remote.reflect_int 1 hm).trans he
  unfold over
  rw [integral_const_mul,integral_add hi hj,hf,he,decodeLoss]
  ring

theorem estimation (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) (t : ℝ) :
    let S := lattice w t
    Integrable (squareErr S S) (μ.prod noise) ∧
      (∫ q, squareErr S S q ∂μ.prod noise) ≤ decodeLoss (w/2) := by
  intro S
  have hS : Measurable S := grid_fixed w t
  have hm : Measurable (squareErr S S) := ((hS.comp measurable_fst).sub
    (hS.comp ((hS.comp measurable_fst).add measurable_snd))).pow_const 2
  have hi : Integrable (fun q : ℝ × ℝ => over (w/2) q.2) (μ.prod noise) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod (over_int (w/2)).1
  have hj : Integrable (squareErr S S) (μ.prod noise) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,squareErr,abs_of_nonneg (sq_nonneg _)]
    exact decode_bound hw t q.1 q.2
  refine ⟨hj,(integral_mono hj hi (fun q => decode_bound hw t q.1 q.2)).trans_eq ?_⟩
  rw [integral_prod _ hi]
  simp only [(over_int _).2,integral_const,probReal_univ,one_smul]

theorem lattice_strategy (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) :
    ∃ t ∈ Ioc (0:ℝ) 1, let S := lattice w t
      Admissible μ S S ∧ (∫ x, (S x-x)^2 ∂μ) ≤ w^2/12 ∧
      (∫ q, squareErr S S q ∂μ.prod noise) ≤ decodeLoss (w/2) := by
  obtain ⟨t,ht,he⟩ := choose_offset μ hw
  exact ⟨t,ht,⟨grid_fixed _ _,grid_fixed _ _,effort_int hw _,(estimation μ hw t).1⟩,
    he,(estimation μ hw t).2⟩

end Wits.Gaussian.Wide
