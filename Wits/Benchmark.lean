/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Bootstrap
public import Wits.I94

@[expose] public section
/- Section 6 and S1. Distinct inputs for the path, the reference, the local
   variation, and each application of the exterior calculation. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.Reference
open Wits.Fine
set_option maxHeartbeats 1000000

def ReferenceInterval (I : ℝ) : Prop :=
  0.16692231009554064768261826809 < I ∧ I < 0.16692231009554064768261826810

theorem reference_rounding {I j : ℝ}
    (i₁ : 166922310095540647682618268095939 ≤ I*10^33)
    (i₂ : I*10^33 ≤ 166922310095540647682618268095960)
    (d₁ : 166922310095540647682575056894767 ≤ j*10^33)
    (d₂ : j*10^33 ≤ 166922310095540647682575056894788) :
    ReferenceInterval I ∧ 4.32112011e-23 < I-j ∧ I-j < 4.32112013e-23 ∧
      I-j ≤ 4.3211201193e-23 := by
  unfold ReferenceInterval
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith

theorem path_rounding :
    (16579826864:ℝ)/10^11-1/37500 = 49731480592/300000000000 ∧
    (0.16577160197:ℝ) < 49731480592/300000000000 := by norm_num

theorem path_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℝ} {p : Ω → ℝ} (hp : Integrable p μ)
    (hmin : ∀ᵐ w ∂μ, 16579826864/10^11 ≤ p w)
    (hround : (∫ w, p w ∂μ) ≤ J+1/37500) : 0.16577160197 < J := by
  have h := integral_mono_ae (integrable_const _) hp hmin
  simp [integral_const,Measure.real] at h
  linarith

theorem coarse_classical_path {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → ℝ} (hp : Integrable p μ)
    (hmin : ∀ᵐ w ∂μ, 16579826864/10^11 ≤ p w)
    (hround : (∫ w, p w ∂μ) ≤ classical.optimum+1/37500)
    (hr : ReferenceInterval benchmark) :
    0.16577160197 < classical.optimum ∧
      classical.optimum < 0.16692231009554064768261826810 :=
  ⟨path_bound hp hmin hround, (sub_pos.mp eq_6_4_left).trans hr.2⟩

def FineInterval (J : ℝ) : Prop :=
  0.166922310095540647682618169 < J ∧ J < 0.166922310095540647682618269

theorem fine_cost {I J : ℝ} (hi : ReferenceInterval I)
    (hg : 0 < I-J) (hu : I-J < 9.82e-26) : FineInterval J := by
  obtain ⟨hl,hr⟩ := hi
  constructor <;> linarith

theorem theorem_6_2_cost {D j t V W : ℝ}
    (hi : ReferenceInterval benchmark) (hr : benchmark-j < 4.32112013e-23)
    (hc : j+central t V W ≤ D) (he : Exterior V W classical.optimum D) :
    (0 < benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.82e-26) ∧
      FineInterval classical.optimum ∧
      benchmark-classical.optimum < 9.813892e-26 ∧
      Wits.Fine.size V W < 2.79e-12 ∧ t < 1.02e-9 := by
  have hl := eq_6_4_left
  obtain ⟨hu,_,hv,ht⟩ := bootstrap (sub_pos.mp hl).le hc hr he
  have hs : benchmark-classical.optimum < 9.82e-26 := by linarith
  exact ⟨⟨hl,hs⟩,fine_cost hi hl hs,hu,hv,ht⟩

theorem refined_6_4 {D j t V W : ℝ} (hr : benchmark-j < 4.32112013e-23)
    (hc : j+central t V W ≤ D) (hs : j+sharp t V W ≤ D)
    (he : Exterior V W classical.optimum D) :
    0 < benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.592222e-26 := by
  have hl := eq_6_4_left
  exact ⟨hl,sharper_cost hr (bootstrap (sub_pos.mp hl).le hc hr he).2.1 (cor_S13_2 hs)⟩

theorem finite_rounding {C₄ C₁₆ : ℝ}
    (h₁ : 0.16692289996435691127299 ≤ C₄)
    (h₂ : C₄ ≤ 0.16692289996435691129181)
    (h₃ : 0.16692231046570862169340 ≤ C₁₆)
    (h₄ : C₁₆ ≤ 0.16692231046570862179481) :
    0.16692289996435691 < C₄ ∧ C₄ < 0.16692289996435692 ∧
    0.16692231046570862 < C₁₆ ∧ C₁₆ < 0.16692231046570863 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem finite_gaps {J C₄ C₁₆ : ℝ} (h : FineInterval J)
    (h₁ : 0.16692289996435691 < C₄) (h₂ : C₄ < 0.16692289996435692)
    (h₃ : 0.16692231046570862 < C₁₆) (h₄ : C₁₆ < 0.16692231046570863) :
    5.89868e-7 < C₄-J ∧ C₄-J < 5.89869e-7 ∧
    3.70167e-10 < C₁₆-J ∧ C₁₆-J < 3.70168e-10 ∧
    1593.5 < (C₄-J)/(C₁₆-J) ∧ (C₄-J)/(C₁₆-J) < 1594.5 := by
  obtain ⟨ha,hb⟩ := h
  have hp : 0 < C₁₆-J := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
end Wits.Gaussian.Reference
