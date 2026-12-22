/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CompareMeans
public import Wits.V13InverseUnit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Shape
open Transfer
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ}
def m4 (g : ℝ → ℝ) (v : ℝ) := ∫ z, |v-g (v+z)|^4 ∂noise

theorem fourth_triangle (a b : ℝ) : |a-b|^4 ≤ 8*(a^4+b^4) := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul (|a-b|),sq_abs]
  have hh := pow_le_pow_left₀ (sq_nonneg (a-b))
    (show (a-b)^2 ≤ 2*(a^2+b^2) by linarith [sq_nonneg (a+b)]) 2
  norm_num
  linarith only [hh,sq_nonneg (a^2-b^2)]

theorem residual (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : Measurable S) (u : Ω × ℝ) :
    S u.1-post (μ.map S) (S u.1+u.2) = est μ S noz u - u.2 := by
  change S u.1-Transfer.H μ S u = _
  rw [posterior_noise μ hs,Transfer.obs];ring

theorem jensen_four (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : Measurable S) :
    Integrable (fun u => est μ S noz u ^ 4) (μ.prod noise) ∧
    (∫ u, est μ S noz u ^ 4 ∂μ.prod noise) ≤ 3 := by
  have h₁ : Integrable (noz : Ω × ℝ → ℝ) (μ.prod noise) := by
    have hsimpa := (snd_moment μ 1).1
    simp only [pow_one,noz] at hsimpa
    exact hsimpa
  obtain ⟨hi,he⟩ := contract_four (NeZero.ne μ) hs (show Measurable noz from measurable_snd)
    h₁ (snd_moment μ 2).1 (snd_moment μ 4).1
  exact ⟨hi,he.trans_eq ((snd_moment μ 4).2.trans (by rw [probReal_univ,noise_four,one_mul]))⟩

theorem fourth (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : Measurable S) :
    Integrable (fun u => m4 (post (μ.map S)) (S u)) μ ∧
    (∫ x, m4 (post (μ.map S)) (S x) ∂μ) ≤ 48 := by
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let f (u : Ω × ℝ) := |S u.1-post (μ.map S) (S u.1+u.2)|^4
  have hm : Measurable f := by
    have hp := (post_cont (μ.map S)).measurable
    unfold f;fun_prop
  obtain ⟨hi,he⟩ := jensen_four μ hs
  obtain ⟨hj,hj'⟩ := snd_moment μ 4
  rw [probReal_univ,noise_four,one_mul] at hj'
  have hh (u : Ω × ℝ) : f u ≤ 8*(est μ S noz u ^ 4 + u.2^4) := by
    unfold f;rw [residual μ hs];exact fourth_triangle _ _
  have hr := (hi.add hj).const_mul (8:ℝ)
  have hf : Integrable f (μ.prod noise) :=
    hr.mono' hm.aestronglyMeasurable (.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f u by unfold f;positivity)];exact hh u)
  have ht := integral_mono hf hr hh
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hj] at ht
  refine ⟨hf.integral_prod_left,?_⟩
  apply le_trans (integral_prod f hf).ge
  linarith only [ht,he,hj']
end Shape

end Wits.Gaussian.V13
