/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeContradiction
public import Wits.WideRisk
public import Wits.RmsCalc
public import Wits.ClipMix

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
structure Bill (μ : Measure Ω) (f : Ω → ℝ → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ f x y
  joint : Measurable (Function.uncurry f)
  int : Integrable (Function.uncurry f) (μ.prod volume)
  price : (∫ p, Function.uncurry f p ∂μ.prod volume) ≤ a

def rms (μ : Measure Ω) (f : Ω → ℝ → ℝ) (y : ℝ) := Real.sqrt (∫ x, f x y ∂μ)
omit [IsProbabilityMeasure μ] in
theorem rms_sq (hb : Bill μ f a) (y : ℝ) :
    rms μ f y ^2 = ∫ x, f x y ∂μ := Real.sq_sqrt (integral_nonneg fun x => hb.nonneg x y)

theorem Bill.bound (hb : Bill μ f (a^2)) : Bound volume (rms μ f) a := by
  have h : (fun y => rms μ f y ^2) = fun y => ∫ x, f x y ∂μ :=
    funext (rms_sq hb)
  refine ⟨hb.joint.stronglyMeasurable.integral_prod_left'.measurable.sqrt,by rw [h];exact hb.int.integral_prod_right,?_⟩
  rw [h]
  have hh := hb.price
  rw [integral_prod_symm _ hb.int] at hh
  exact hh

theorem Bill.col (hb : Bill μ f a) :
    ∀ᵐ y : ℝ, Integrable (fun x => f x y) μ := hb.int.prod_left_ae

omit [IsProbabilityMeasure μ] in
theorem Bill.add (hf : Bill μ f a) (hg : Bill μ g b) :
    Bill μ (fun x y => f x y+g x y) (a+b) := by
  refine ⟨fun x y => add_nonneg (hf.nonneg x y) (hg.nonneg x y),
    hf.joint.add hg.joint,hf.int.add hg.int,?_⟩
  exact (integral_add hf.int hg.int).le.trans (add_le_add hf.price hg.price)

omit [IsProbabilityMeasure μ] in
theorem Bill.mul (hf : Bill μ f a) (hc : 0 ≤ c) :
    Bill μ (fun x y => c * f x y) (c*a) := by
  refine ⟨fun x y => mul_nonneg hc (hf.nonneg x y),
    measurable_const.mul hf.joint,hf.int.const_mul _,?_⟩
  exact (integral_const_mul c (Function.uncurry f) (μ := μ.prod volume)).le.trans
    (mul_le_mul_of_nonneg_left hf.price hc)

theorem bill_of_rows (hn : ∀ x y, 0 ≤ f x y)
    (hm : Measurable (Function.uncurry f)) (hi : ∀ x, Integrable (f x))
    (hg : ∀ x, (∫ y, f x y) ≤ U x) (hu : Integrable U μ)
    (hp : (∫ x, U x ∂μ) ≤ a) : Bill μ f a := by
  have ht : Integrable (fun x => ∫ y, f x y) μ := by
    refine hu.mono' (hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (hn x))]
    exact hg x
  have hh : Integrable (Function.uncurry f) (μ.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall hi,?_⟩
    apply ht.congr
    filter_upwards with x
    exact integral_congr_ae (.of_forall fun y =>
      (Real.norm_of_nonneg (hn x y)).symm)
  refine ⟨hn,hm,hh,?_⟩
  rw [integral_prod _ hh]
  exact (integral_mono ht hu hg).trans hp
end Swap

end Wits.Gaussian.V11
