/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionGap
public import Wits.GainWork

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {S h : ℝ → ℝ} {a b C w : ℝ}
theorem squared_loss (ha : Admissible p.source S h) (hab : a ≤ b)
    (hC : control p a b C) (_hw : 0 ≤ w) (hf : ∀ x ∈ Icc a b, w ≤ dens p x) :
    ∃ (L m : ℝ → ℝ), Integrable L ∧ (∀ x, 0 ≤ L x) ∧
      (∫ x, L x) ≤ p.cost S h-p.optimum ∧
      ∀ x ∈ Icc a b, w*(p.k^2 / D p C)*(x-m (S x))^2 ≤ L x := by
  obtain ⟨U,d,g,hu,hu',hm,hc,hj⟩ := reduced ha
  obtain ⟨hi,hn,he⟩ := Gain.work_estimate hu
  have hf' : Admissible p.source U (p.fit U) := fitted_admissible p.source_moment.1 hu
  have hcf : p.cost U (p.fit U) ≤ p.k^2*p.σ^2 :=
    (refit p.source_moment.1 hu _).trans hc
  letI : IsProbabilityMeasure (p.source.map U) := (Measure.isProbabilityMeasure_map_iff hu.sig.aemeasurable).mpr inferInstance
  have hg (y) : |p.fit U y| ≤ 2*|y|+2*p.σ :=
    (post_growth (signal_moment p.source_moment.1 hu).2.1 y).trans
      (add_le_add_right (p.signal_norm hu hc) _)
  obtain ⟨T,ht,_,_⟩ := excess_formula p.Kpos p.source_moment.1 hu
  have ht' (x) : Opt (p.k^2) (R (p.fit U)) x (T x) := (ht x).1
  choose m hm' hm'' using center_row (post_cont (p.source.map U)) (post_mono (p.source.map U)) hg ht'
    (fun x => small_row hf' hm hcf (ht' x)) hC hab
  refine ⟨_,m ∘ g,hi,hn,he.trans (sub_le_sub hj le_rfl),?_⟩
  intro x hx
  have hmin : p.minimum (p.fit U) x = row (p.k^2) (R (p.fit U)) x (T x) := by
    apply IsLeast.csInf_eq
    exact ⟨mem_range_self _,by rintro _ ⟨v,rfl⟩;exact ht' x v⟩
  rw [Gain.work,excess,hmin,hu',Function.comp_apply,mul_assoc]
  exact mul_le_mul (hf x hx) (hm'' _ x hx)
    (by have := D_pos p C;positivity) (gaussianPDFReal_nonneg ..)

end Wits.Gaussian.Resolution
