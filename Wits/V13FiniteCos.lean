/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteCentered

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Real (pi cos exp)
theorem mean_cos (p : Parameters) (t : ℝ) :
    Integrable (fun x => cos (t*x)) p.source ∧
    (∫ x, cos (t*x) ∂p.source) = exp (-(p.σ^2*t^2/2)) := by
  let f : ℝ → ℂ := fun x => Complex.exp ((t:ℂ)*x*Complex.I)
  have hf : Continuous f := by unfold f;fun_prop
  have hi : Integrable f p.source := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards with x
    simp [f,Complex.norm_exp]
  have he : (fun x => cos (t*x)) = fun x => RCLike.re (f x) := by
    ext x
    change _ = (Complex.exp ((t:ℂ)*x*Complex.I)).re
    simp [Complex.exp_re]
  have hz : (∫ x, f x ∂p.source) = Complex.exp (((-(p.σ^2*t^2/2):ℝ):ℂ)) := by
    unfold f
    rw [← charFun_apply_real]
    refine (charFun_gaussianReal t).trans ?_
    change Complex.exp (t*((0:ℝ):ℂ)*Complex.I-((p.σ^2:ℝ):ℂ)*t^2/2) = _
    congr 1
    push_cast
    ring
  rw [he,integral_re hi,hz]
  exact ⟨hi.re,Complex.exp_ofReal_re _⟩

theorem cos_point (hw : 0 < w) (x : ℝ) :
    1-Real.cos ((2*Real.pi/w)*x) ≤ ((2*Real.pi/w)^2/2)*(lattice w (1/2) x-x)^2 := by
  obtain ⟨n,hn⟩ := center_membership w x
  have ht := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi/w*x - (n:ℝ)*(2*Real.pi))
  rw [Real.cos_sub_int_mul_two_pi] at ht
  rw [← hn]
  have he : (2*Real.pi/w*x - (n:ℝ)*(2*Real.pi))^2 = (2*Real.pi/w)^2*(w*(n:ℝ)-x)^2 := by
    field_simp
    ring
  linarith only [ht,he]

theorem cosine_bound (p : Parameters) (hw : 0 < w) :
    1-exp (-(p.σ^2*(2*Real.pi/w)^2/2)) ≤ ((2*Real.pi/w)^2/2)*M p w := by
  obtain ⟨hi,he⟩ := mean_cos p (2*Real.pi/w)
  have hj : Integrable (fun x => (lattice w (1/2) x-x)^2) p.source := effort_int hw _
  have hh : (∫ x, 1-cos ((2*Real.pi/w)*x) ∂p.source) ≤
      ∫ x, ((2*Real.pi/w)^2/2)*(lattice w (1/2) x-x)^2 ∂p.source :=
    integral_mono ((integrable_const _).sub hi) (hj.const_mul _) (cos_point hw)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    he,integral_const_mul] at hh
  unfold M
  simp_rw [nearest hw,sq_abs]
  exact hh
end Wits.Gaussian.V13.Fin
