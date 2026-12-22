/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffPrice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

theorem proj_meas (hp : H.projects M P) : Measurable P := by
  classical
  have he : P = (Icc a b).piecewise (M.line P) H.T := by
    ext y
    by_cases hy : y ∈ Icc a b
    · simp [hy,M.line_eq hp.2.1 hy]
    simp [hy,hp.1 _ hy]
  rw [he]
  exact (M.line_cont _).measurable.piecewise measurableSet_Icc H.meas

theorem proj_moment (hp : H.projects M P) : Integrable (fun x => P x ^2) p.source := by
  apply (integrableOn_univ.mp)
  rw [← union_compl_self (Icc a b)]
  apply IntegrableOn.union (((M.continuous hp.2.1).fun_pow 2).integrableOn_compact isCompact_Icc)
  apply H.moment.integrableOn.congr_fun _ measurableSet_Icc.compl
  intro x hx
  simp only [hp.1 x hx]

theorem moment_map : Integrable (fun u => u^2) (p.source.map H.T) :=
  (integrable_map_measure (by fun_prop : Measurable (fun u : ℝ => u^2)).aestronglyMeasurable
    H.meas.aemeasurable).mpr H.moment

theorem post_bound : ∃ B ≥ 0, Continuous (p.fit H.T) ∧ ∀ y, |p.fit H.T y| ≤ 2*|y|+B := by
  letI : IsProbabilityMeasure (p.source.map H.T) := (Measure.isProbabilityMeasure_map_iff H.meas.aemeasurable).mpr inferInstance
  exact ⟨_,Real.sqrt_nonneg _,post_cont _,post_growth H.moment_map⟩

theorem admissible (hf : Measurable f) (hi : Integrable (fun x => f x ^2) p.source) :
    Admissible p.source f (p.fit H.T) := by
  obtain ⟨B,hB,hc,hg⟩ := H.post_bound
  refine ⟨hf,hc.measurable,?_,product_integrable hf hc hB hg ?_⟩
  · have h1 : MemLp f 2 p.source := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
    have h2 : MemLp (fun x : ℝ => x) 2 p.source :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr p.source_moment.1
    exact (memLp_two_iff_integrable_sq (h1.sub h2).aestronglyMeasurable).mp (h1.sub h2)
  apply ((hi.const_mul (18:ℝ)).add (integrable_const (2*(2+B)^2))).mono'
    (((R_cont hc hB hg).measurable.comp hf).aestronglyMeasurable)
  refine .of_forall fun x => ?_
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (R_nn _ _)]
  exact risk_quad hB hg _

theorem proj_adm (hp : H.projects M P) : Admissible p.source P (p.fit H.T) :=
  H.admissible (H.proj_meas hp) (H.proj_moment hp)
theorem adm : Admissible p.source H.T (p.fit H.T) := H.admissible H.meas H.moment

def priceRow (P : ℝ → ℝ) (x : ℝ) := dens p x*
  (row (p.k^2) (R (p.fit H.T)) x (P x) - row (p.k^2) (R (p.fit H.T)) x (H.T x))
theorem row_cost (hp : H.projects M P) :
    Integrable (H.priceRow P) ∧
    (∫ x in Icc a b, H.priceRow P x) = p.cost P (p.fit H.T) - p.cost H.T (p.fit H.T) := by
  have ha := H.proj_adm hp
  have hi := row_int ha (p.k^2)
  have ht := row_int H.adm (p.k^2)
  obtain ⟨hj,he⟩ := Gain.to_density (p := p) (hi.sub ht)
  refine ⟨hj,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [priceRow,hp.1 x hx]),
    cost,J_row ha,J_row H.adm,← integral_sub hi ht]
  exact he
end Branch

end Wits.Gaussian.Spline.Off
