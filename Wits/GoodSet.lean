/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Velocity

@[expose] public section
/- Integrate the velocity using Fubini before applying the fundamental theorem
   to individual trajectories. No differentiability in a Banach space assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

def clock : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure clock := by
  constructor
  simp [clock]
theorem integrate_path {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f v : ℝ → α → ℝ} {a : ℝ} (hm : Measurable (Function.uncurry v))
    (hf : ∀ t, Measurable (f t))
    (hd : ∀ x t, HasDerivAt (fun s => f s x) (v t x) t)
    (hb : ∀ t, Bound ν (v t) a) :
    Bound ν (fun x => f 1 x - f 0 x) a := by
  let F := fun p : ℝ × α => v p.1 p.2 ^ 2
  have hF : Measurable F := hm.pow_const 2
  have hn : ∀ p, ‖F p‖ = F p := fun p => by unfold F; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hi : Integrable F (clock.prod ν) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun t => (hb t).int),?_⟩
    simp_rw [hn]
    apply (integrable_const (a^2)).mono' hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with t
    change ‖∫ x, v t x ^2 ∂ν‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact (hb t).sq
  have he : (∫ p, F p ∂clock.prod ν) ≤ a^2 := by
    rw [integral_prod _ hi]
    apply (integral_mono hi.integral_prod_left (integrable_const (a^2)) (fun t => (hb t).sq)).trans
    simp
  rw [integral_prod_symm _ hi] at he
  have hl : ∀ᵐ x ∂ν, (f 1 x-f 0 x)^2 ≤ ∫ t, F (t,x) ∂clock := by
    filter_upwards [hi.prod_left_ae] with x hx
    have m : Measurable (fun t => v t x) := hm.comp (measurable_id.prodMk measurable_const)
    have k := cs (f := fun t => v t x) (g := fun _ => (1:ℝ)) hx
      (integrable_const _) m measurable_const
    have i : Integrable (fun t => v t x) clock := by simpa using k.1
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => f s x) (f' := fun s => v s x) (a := 0) (b := 1) (fun t _ => hd x t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr i)
    rw [intervalIntegral.integral_of_le zero_le_one] at e
    rw [← e]
    simpa [F,clock] using k.2
  have mm := (hf 1).sub (hf 0)
  have i : Integrable (fun x => (f 1 x-f 0 x)^2) ν := by
    apply hi.integral_prod_right.mono' (mm.pow_const 2).aestronglyMeasurable
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  exact ⟨mm,i,(integral_mono_ae i hi.integral_prod_right hl).trans he⟩

theorem good_path {B a : ℝ} (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1)
    (hu : Measurable U) (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x - U x| ≤ B)
    (ha : 0 ≤ a) (h4 : (∫ x, (V x-U x)^4 ∂μ) ≤ a^4) :
    Bound (μ.prod noise) (fun p => est μ V noz p - est μ U noz p) (7*a) := by
  let D := fun x => V x-U x
  have hd : Measurable D := hv.sub hu
  have h := integrate_path (ν := μ.prod noise) (f := fun s => est μ (lin U D s) noz)
    (v := fun s => vel μ (lin U D s) D) (a := 7*a)
    (mvel μ hu hd) (fun s => mest μ (mlin hu hd s) measurable_snd)
    (path_diff hμ hu hd hb) (fun s => velocity hμ hm (mlin hu hd s) hd hb ha h4)
  rw [show lin U D 1 = V by ext;unfold lin D;ring,
      show lin U D 0 = U by ext;unfold lin;ring] at h
  exact h
end Wits.Gaussian.Transfer
