/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteCrossing

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- Reflection of an optimal selector, with no symmetry hypothesis on T. -/
def flipLaw (f : ℝ → ℝ) (x : ℝ) := -f (-x)

theorem reflect_map (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
  simpa using (gaussianReal_map_const_mul (μ := 0) (v := v) (-1))

theorem reflect_int {f : ℝ → ℝ} (v : ℝ≥0) (hf : Measurable f) :
    (∫ x, f (-x) ∂gaussianReal 0 v) = ∫ x, f x ∂gaussianReal 0 v := by
  have h := integral_map (μ := gaussianReal 0 v) measurable_neg.aemeasurable hf.aestronglyMeasurable
  rw [reflect_map] at h
  exact h.symm

theorem reflect_fit (p : Parameters) {T : ℝ → ℝ} (hm : Measurable T) :
    p.fit (flipLaw T) = flipLaw (p.fit T) := by
  funext y
  have hT : Measurable (flipLaw T) := (hm.comp measurable_neg).neg
  have he : Z (p.source.map (flipLaw T)) y = Z (p.source.map T) (-y) := by
    rw [Z,Z,integral_map hT.aemeasurable (Wcont _).aestronglyMeasurable,
      integral_map hm.aemeasurable (Wcont _).aestronglyMeasurable]
    have hh : Measurable (fun x => W (-y) (T x)) := (Wcont _).measurable.comp hm
    apply Eq.trans _ (reflect_int _ hh)
    exact integral_congr_ae (.of_forall fun x => by
      simp only [flipLaw,W,show -T (-x)-y = -(T (-x)- -y) by ring,neg_sq])
  have he' : M (p.source.map (flipLaw T)) y = -M (p.source.map T) (-y) := by
    have hg (z : ℝ) : Measurable (fun x => x*W z x) := measurable_id.mul (Wcont z).measurable
    rw [M,M,integral_map hT.aemeasurable (hg _).aestronglyMeasurable,
      integral_map hm.aemeasurable (hg _).aestronglyMeasurable]
    have hh := (hg (-y)).comp hm
    change _ = -∫ x, ((fun v => v * W (-y) v) ∘ T) x ∂gaussianReal 0 ⟨p.σ^2,sq_nonneg _⟩
    erw [← reflect_int _ hh,← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [Function.comp_apply,flipLaw,W,show -T (-x)-y = -(T (-x)- -y) by ring,neg_sq,neg_mul])
  unfold fit flipLaw post
  rw [show (fun x => -T (-x)) = flipLaw T from rfl,he,he',neg_div]

theorem reflect_risk {h : ℝ → ℝ} (hm : Measurable h) (v : ℝ) :
    R (flipLaw h) v = R h (-v) := by
  have hh : Measurable (fun z => (-v-h (-v+z))^2) := by fun_prop
  unfold R
  apply Eq.trans _ (reflect_int _ hh)
  exact integral_congr_ae (.of_forall fun z => by
    simp only [flipLaw,neg_add];ring)

theorem reflect_policy {p : Parameters} {T h : ℝ → ℝ} (hp : Policy p T h) :
    Policy p (flipLaw T) (flipLaw h) := by
  have he (x v : ℝ) :
      row (p.k^2) (R (flipLaw h)) x v = row (p.k^2) (R h) (-x) (-v) := by
    rw [row,row,reflect_risk hp.adm.recv]
    ring
  have hh (x) : row (p.k^2) (R (flipLaw h)) x (flipLaw T x) =
      score p T h (-x) := by rw [he,flipLaw,neg_neg];rfl
  have hs : ∀ x, |flipLaw T x| ≤ 2*|x|+2*p.σ := fun x => by
    simpa [flipLaw] using hp.sig (-x)
  have hr : ∀ y, |flipLaw h y| ≤ 2*|y|+2*p.σ := fun y => by
    simpa [flipLaw] using hp.recv (-y)
  have hfit : flipLaw h = p.fit (flipLaw T) := by rw [reflect_fit p hp.adm.sig,hp.fit];rfl
  have hi : Integrable (score p T h) p.source :=
    (hp.adm.effort.const_mul _).add hp.adm.est.integral_prod_left
  have hi' : Integrable (score p T h) (p.source.map (fun x => -x)) := by
    erw [source,reflect_map];exact hi
  have ha : Admissible p.source (flipLaw T) (flipLaw h) := by
    have hT : Measurable (flipLaw T) := (hp.adm.sig.comp measurable_neg).neg
    letI : IsProbabilityMeasure (p.source.map (flipLaw T)) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    apply admissible_of_row p.Kpos hT
      (by rw [hfit]; exact post_cont _) (by have := p.hs;positivity : 0 ≤ 2*p.σ) hr
    simp_rw [hh]
    exact hi'.comp_measurable measurable_neg
  refine ⟨ha,?_,?_,hs,hr,hfit⟩
  · rw [← hp.best,cost,J_row hp.adm,J_row ha]
    simp_rw [hh]
    exact reflect_int _ (score_cont hp).measurable
  intro x v
  rw [hh,he]
  exact hp.opt (-x) (-v)
end Wits.Gaussian.Remote
