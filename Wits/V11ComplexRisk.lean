/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Agreement
public import Wits.Coefficients

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def extension (h : ℝ → ℝ) (z : ℂ) : ℂ := ∫ y, cw h z y
def complexRisk (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  (unitFactor:ℂ) * (z^2 * extension (fun _ => 1) z-2*z*extension h z+
    extension (fun y => (h y)^2) z)
def primitive (K : ℝ) (h : ℝ → ℝ) (z : ℂ) :=
  z^2/2 + ((2*K:ℝ)⁻¹:ℝ) * complexRisk h z

theorem extension_real (h : ℝ → ℝ) (x : ℝ) :
    extension h (x:ℂ) = (cv h x:ℂ) := by
  unfold extension cv
  rw [← integral_complex_ofReal]
  simp [cw,complexW,W]

theorem extend_risk (hd : Continuous h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) :
    Differentiable ℂ (complexRisk h) ∧ ∀ v : ℝ, complexRisk h v = (R h v:ℂ) := by
  have h0 (y : ℝ) : |(1:ℝ)| ≤ 1+major b y := by
    rw [abs_one];exact le_add_of_nonneg_right (by unfold major;positivity)
  have h1 (y) : |h y| ≤ 1+major b y := by
    nlinarith [sq_nonneg (|h y|-1),sq_abs (h y),major_bound hb (hg y)]
  have h2 (y) : |(h y)^2| ≤ 1+major b y := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith [major_bound hb (hg y)]
  have he : R h = fun v => unitFactor *
      (v^2*cv (fun _ => 1) v-2*v*cv h v+cv (fun y => (h y)^2) v) := by
    funext v
    have hv := (cv_int hb (f := fun _ => 1) continuous_const h0 v).const_mul (v^2)
    have hw := (cv_int hb hd h1 v).const_mul (2*v)
    have hu := cv_int hb (f := fun y => (h y)^2) (hd.pow 2) h2 v
    rw [translated v hd.measurable]
    have hi : Integrable (fun y => v^2*(1*W v y)-2*v*(h y*W v y)) := hv.sub hw
    dsimp only [cv]
    rw [← integral_const_mul,← integral_const_mul,← integral_sub hv hw,
      ← integral_add hi hu,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [normalize,show W y v = W v y by unfold W; rw [sub_sq_comm]]
    ring
  constructor
  · have h3 : Differentiable ℂ (extension (fun _ => 1)) :=
      cw_entire hb (f := fun _ => 1) continuous_const h0
    have h4 : Differentiable ℂ (extension h) := cw_entire hb hd h1
    have h5 : Differentiable ℂ (extension (fun y => (h y)^2)) := cw_entire hb (hd.pow 2) h2
    unfold complexRisk
    fun_prop
  intro v
  rw [he]
  simp only [complexRisk,extension_real]
  push_cast
  ring

theorem extend_inverse (K : ℝ) (hd : Continuous h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) :
    Differentiable ℂ (primitive K h) ∧ Differentiable ℂ (deriv (primitive K h)) ∧
    (∀ x : ℝ, primitive K h x = ((x^2/2+(2*K)⁻¹*R h x:ℝ):ℂ)) ∧
    ∀ x : ℝ, deriv (primitive K h) x = (inverseState K (R h) x : ℂ) := by
  obtain ⟨h1,h2⟩ := extend_risk hd hb hg
  have hf : Differentiable ℂ (primitive K h) := by unfold primitive; fun_prop
  have he (x : ℝ) : primitive K h x = ((x^2/2+(2*K)⁻¹*R h x:ℝ):ℂ) := by
    simp only [primitive,h2]
    push_cast
    rfl
  refine ⟨hf,fun z => (hf.analyticAt z).deriv.differentiableAt,he,?_⟩
  intro x
  have h3 : HasDerivAt (fun t => t^2/2 + (2*K)⁻¹*R h t)
      (inverseState K (R h) x) x := by
    have h4 := (risk_smooth hd hb hg x).hasDerivAt
    convert ((((hasDerivAt_id' x).pow 2).div_const 2).add (h4.const_mul (2*K)⁻¹)) using 1
    unfold inverseState
    ring
  have h5 := (hf (x:ℂ)).hasDerivAt.comp_ofReal
  simp_rw [he] at h5
  exact h5.unique h3.ofReal_comp

end Wits.Gaussian.V11
