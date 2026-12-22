/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PointInformation

@[expose] public section
/- v8 L483. All private and common randomness is bundled into A.
   No independence between the components of A is needed. -/
open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.Parameters
variable (p : Parameters)
set_option maxHeartbeats 1200000

theorem finite_energy_admissible {S h : ℝ → ℝ} (hs : Measurable S) (hh : Measurable h)
    (hi : Integrable (p.energy S h) (p.source.prod noise)) :
    Admissible p.source S h := by
  have hk := p.Kpos
  have hm : Measurable (squareErr S h) := by unfold squareErr;fun_prop
  have he : Integrable (squareErr S h) (p.source.prod noise) := by
    apply hi.mono' hm.aestronglyMeasurable
    refine .of_forall fun w => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ squareErr S h w from sq_nonneg _)]
    exact le_add_of_nonneg_left (mul_nonneg hk.le (sq_nonneg _))
  have h1 : Integrable (fun w : ℝ × ℝ => (S w.1-w.1)^2) (p.source.prod noise) := by
    apply ((hi.sub he).const_mul (p.k^2)⁻¹).congr
    refine .of_forall fun w => ?_
    simp only [Pi.sub_apply,energy,add_sub_cancel_right,inv_mul_cancel_left₀ hk.ne']
  have h2 := h1.integral_prod_left
  exact ⟨hs,hh,by simpa using h2,he⟩

variable {A : Type*} [MeasurableSpace A]
def seedLoss (S h : A × ℝ → ℝ) (z : A × ℝ × ℝ) :=
  p.energy (fun x => S (z.1,x)) (fun y => h (z.1,y)) z.2

theorem measurable_seedLoss {S h : A × ℝ → ℝ} (hs : Measurable S) (hh : Measurable h) :
    Measurable (p.seedLoss S h) := by
  unfold seedLoss energy squareErr
  fun_prop

theorem seed_cost {μ : Measure A} [IsProbabilityMeasure μ] {S h : A × ℝ → ℝ}
    (hs : Measurable S) (hh : Measurable h)
    (hi : Integrable (p.seedLoss S h) (μ.prod (p.source.prod noise))) :
    (∀ᵐ a ∂μ, Admissible p.source (fun x => S (a,x)) (fun y => h (a,y))) ∧
    p.optimum ≤ ∫ z, p.seedLoss S h z ∂μ.prod (p.source.prod noise) := by
  have ha : ∀ᵐ a ∂μ, Admissible p.source (fun x => S (a,x)) (fun y => h (a,y)) := by
    filter_upwards [hi.prod_right_ae] with a hi'
    exact p.finite_energy_admissible (hs.comp (measurable_const.prodMk measurable_id))
      (hh.comp (measurable_const.prodMk measurable_id)) hi'
  refine ⟨ha,?_⟩
  rw [integral_prod _ hi]
  have h1 : (∫ _ : A, p.optimum ∂μ) = p.optimum := by simp
  apply h1.ge.trans
  apply integral_mono_ae (integrable_const _) hi.integral_prod_left
  filter_upwards [ha] with a had
  exact (cost_lower p.Kpos had).trans_eq (p.energy_integral had).2.symm

theorem independent_seeds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {xz : Ω → ℝ × ℝ} (ha : Measurable a) (hx : Measurable xz)
    (hxz : μ.map xz = p.source.prod noise) (hind : IndepFun a xz μ)
    {S h : A × ℝ → ℝ} (hs : Measurable S) (hh : Measurable h)
    (hi : Integrable (fun ω => p.seedLoss S h (a ω,xz ω)) μ) :
    p.optimum ≤ ∫ ω, p.seedLoss S h (a ω,xz ω) ∂μ := by
  have hm := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hx.aemeasurable).mp hind
  rw [hxz] at hm
  have hv := p.measurable_seedLoss hs hh
  have hprod : Integrable (p.seedLoss S h) ((μ.map a).prod (p.source.prod noise)) := by
    rw [← hm]
    exact (integrable_map_measure hv.aestronglyMeasurable
      (ha.prodMk hx).aemeasurable).mpr hi
  letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have hb := (p.seed_cost hs hh hprod).2
  rw [← hm,integral_map (ha.prodMk hx).aemeasurable hv.aestronglyMeasurable] at hb
  exact hb
end Wits.Gaussian.Parameters
