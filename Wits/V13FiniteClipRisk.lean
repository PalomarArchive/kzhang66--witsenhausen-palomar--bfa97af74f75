/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteClip

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem can_send (w b : ℝ) : Measurable (send w b) := by
  have hm := grid_fixed w (1/2)
  unfold send bound
  fun_prop

theorem clip_noise (hw : 0 < w) (hb : 0 ≤ b) (hg : b ∈ grid w) (x z : ℝ) :
    (send w b x-send w b (send w b x+z))^2 ≤ over (w/2) z := by
  have hx : |send w b x| ≤ b := bound_abs hb _
  have he := nearer hx (lattice w (1/2) (send w b x+z))
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs,sub_sq_comm,sub_sq_comm (lattice _ _ _)] at hh
  have hu := decode_bound hw (1/2) (send w b x) z
  rw [grid_fixed_point hw (clipped_grid hg x)] at hu
  exact hh.trans hu

theorem clipped_risk (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w)
    (hb : 0 ≤ b) (hg : b ∈ grid w) :
    let S := send w b
    Integrable (squareErr S S) (μ.prod noise) ∧
      (∫ q, squareErr S S q ∂μ.prod noise) ≤ decodeLoss (w/2) := by
  intro S
  have hS : Measurable S := can_send _ _
  have hm : Measurable (squareErr S S) := ((hS.comp measurable_fst).sub
    (hS.comp ((hS.comp measurable_fst).add measurable_snd))).pow_const 2
  have hi : Integrable (fun q : ℝ × ℝ => over (w/2) q.2) (μ.prod noise) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod (over_int (w/2)).1
  have hj : Integrable (squareErr S S) (μ.prod noise) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,squareErr,abs_of_nonneg (sq_nonneg _)]
    exact clip_noise hw hb hg q.1 q.2
  refine ⟨hj,(integral_mono hj hi (fun q => clip_noise hw hb hg q.1 q.2)).trans_eq ?_⟩
  rw [integral_prod _ hi]
  simp only [(over_int _).2,integral_const,probReal_univ,one_smul]
end Wits.Gaussian.V13.Fin
