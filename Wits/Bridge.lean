/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Model
public import Wits.Uniform
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits
set_option maxHeartbeats 600000
/- Identification of a relaxed limit in Lemma 2.1. U need not be a function
   of X. Atomlessness is stated as a zero-mass condition on singletons. -/
theorem relaxed_identification {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X U : Ω → ℝ} {K : ℝ} {R T : ℝ → ℝ} (hk : 0 < K)
    (hn : ∀ x, μ {ω | X ω = x} = 0) (hT : ∀ x, Opt K R x (T x))
    (hu : Integrable (fun ω => row K R (X ω) (U ω)) μ)
    (ht : Integrable (fun ω => row K R (X ω) (T (X ω))) μ)
    (hj : (∫ ω, row K R (X ω) (U ω) ∂μ) ≤ ∫ ω, row K R (X ω) (T (X ω)) ∂μ) :
    U =ᵐ[μ] T ∘ X := by
  let A := {x | ∃ a b, Opt K R x a ∧ Opt K R x b ∧ a < b}
  have haz : μ (X ⁻¹' A) = 0 := by
    rw [show X ⁻¹' A = ⋃ x ∈ A, {ω | X ω = x} by ext ω; simp]
    exact (measure_biUnion_null_iff (ties_countable hk R)).mpr (fun x _ => hn x)
  have hnt : ∀ᵐ ω ∂μ, X ω ∉ A := by rw [ae_iff]; simpa only [not_not] using! haz
  have hg : (0 : Ω → ℝ) ≤ fun ω => row K R (X ω) (U ω) - row K R (X ω) (T (X ω)) :=
    fun ω => sub_nonneg.mpr (hT _ _)
  have he : (∫ ω, row K R (X ω) (U ω) - row K R (X ω) (T (X ω)) ∂μ) = 0 :=
    le_antisymm (by rw [integral_sub hu ht]; linarith) (integral_nonneg hg)
  filter_upwards [hnt,(integral_eq_zero_iff_of_nonneg hg (hu.sub ht)).mp he] with ω ha h
  have ho : Opt K R (X ω) (U ω) := fun z => (sub_eq_zero.mp h).le.trans (hT _ _)
  rcases lt_trichotomy (U ω) (T (X ω)) with p|p|p
  · exact (ha ⟨_,_,ho,hT _,p⟩).elim
  · exact p
  · exact (ha ⟨_,_,hT _,ho,p⟩).elim

theorem least_trace {K : ℝ} {R T : ℝ → ℝ} (hk : 0 < K) (hR : Continuous R)
    (hT : ∀ x, Opt K R x (T x)) (x : ℝ) :
    Opt K R x (sSup (T '' Iio x)) ∧ ∀ w, Opt K R x w → sSup (T '' Iio x) ≤ w := by
  have hm := mono_choice hk hT
  refine ⟨closed_choice hR (tendsto_id.mono_left nhdsWithin_le_nhds) (hm.tendsto_nhdsLT x)
    (.of_forall hT), ?_⟩
  intro v hv
  apply csSup_le ((nonempty_Iio).image T)
  rintro _ ⟨y,hy,rfl⟩
  exact ordered hk hy (hT y) hv

namespace Gaussian
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}

theorem prior_lower (hi : Integrable (fun u : ℝ => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) (y : ℝ) :
    Real.exp (-((|y|+2*σ)^2)/2) ≤ Z μ y := by
  have h := (posterior_bound hi y).2.2
  have h' := pow_le_pow_left₀ (add_nonneg (abs_nonneg y) (Real.sqrt_nonneg _))
    (add_le_add_right hb |y|) 2
  exact (Real.le_log_iff_exp_le (Zpos μ y)).mp (by linarith)

theorem normalized_floor (hi : Integrable (fun u : ℝ => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) (y : ℝ) :
    (1/4)*Real.exp (-y^2-4*(σ+1)^2) < density μ y / density μ 0 := by
  have hσ : 0 ≤ σ := by linarith [Real.sqrt_nonneg (∫ u, u^2 ∂μ)]
  have h1 : Z μ 0 ≤ 1 := by
    have h := integral_mono (Zint μ 0) (integrable_const (1:ℝ)) (fun u => Wle 0 u)
    simpa [Z] using h
  have h2 : -y^2-4*(σ+1)^2 < -((|y|+2*σ)^2)/2 := by
    nlinarith [sq_nonneg (|y|-2*σ),sq_abs y]
  have h3 := (Real.exp_lt_exp.mpr h2).trans_le (prior_lower hi hb y)
  rw [density_eq,density_eq,mul_div_mul_left _ _ norm_pos.ne',lt_div_iff₀ (Zpos μ 0)]
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-y^2-4*(σ+1)^2)).le
  linarith [Real.exp_pos (-y^2-4*(σ+1)^2)]

theorem normalized_zero (hi : Integrable (fun u : ℝ => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) :
    1 / density μ 0 ≤ 4*Real.exp (2*σ^2) := by
  have h1 : Real.exp (-(2*σ^2)) ≤ Z μ 0 := by
    convert prior_lower hi hb 0 using 1
    rw [abs_zero]
    congr 1; ring
  rw [Real.exp_neg] at h1
  have hh : 1 ≤ Z μ 0 * Real.exp (2*σ^2) := by
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp h1
  have h2 : 1 ≤ 4*unitFactor := by
    unfold unitFactor
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four,Real.sq_sqrt (by positivity : 0 < 2*Real.pi).le]
  rw [div_le_iff₀ (density_pos μ 0),density_eq]
  linarith [mul_le_mul h2 hh (by norm_num) (by linarith : 0 ≤ 4*unitFactor)]

theorem recovered_receiver (hi : Integrable (fun u : ℝ => u^2) μ)
    (hb : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ) (y : ℝ) :
    let P := fun t => density μ t / density μ 0
    y + Uniform.clip (|y|+2*(σ+1)) (deriv P y / max (P y) ((1/4)*Real.exp (-y^2-4*(σ+1)^2))) =
      post μ y := by
  have h := normalized_floor hi hb y
  have hz := (density_pos μ 0).ne'
  have hd : DifferentiableAt ℝ (density μ) y := by
    rw [show density μ = fun z => unitFactor * Z μ z from funext (density_eq μ)]
    exact ((Zderiv μ y).const_mul _).differentiableAt
  dsimp only
  rw [max_eq_left h.le,deriv_div_const,div_div_div_cancel_right₀ hz]
  have hn : |post μ y-y| ≤ |y|+Real.sqrt (∫ u, u^2 ∂μ) := by
    obtain ⟨h1,h2,h3⟩ := posterior_bound hi y
    exact le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)
  have e := score_normalized μ y
  rw [show deriv (density μ) y/density μ y = post μ y-y by linarith,
    Uniform.unclipped (by linarith : |post μ y-y| ≤ |y|+2*(σ+1))]
  ring
end Gaussian
end Wits
