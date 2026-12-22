/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Comparison

@[expose] public section
/- Eq. (2.4) and the comparison of actual executed actions in the
   independent-noise model. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 700000

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S h : ℝ → ℝ} {K : ℝ}

omit [IsProbabilityMeasure μ] in
theorem row_int (ha : Admissible μ S h) (K : ℝ) :
    Integrable (fun x => row K (R h) x (S x)) μ :=
  (ha.effort.const_mul _).add ha.est.integral_prod_left

/-- Eq. (2.4). The witness is a measurable largest minimizer and is
    admissible together with the fitted receiver. -/
theorem excess_formula (hk : 0 < K) (hx : Integrable (fun x : ℝ => x^2) μ)
    (ha : Admissible μ S h) :
    let d := post (μ.map S)
    ∃ T, (∀ x, Last K (R d) x (T x)) ∧ Admissible μ T d ∧
      (∫ x, row K (R d) x (S x) - row K (R d) x (T x) ∂μ) ≤ J μ K S d - Jstar μ K := by
  let d := post (μ.map S)
  letI : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hi := (signal_moment hx ha).2.1
  obtain ⟨T,hm,ht,_⟩ := posterior_selector hi hk
  have hh := fitted_admissible hx ha
  have hg : Integrable (fun x => row K (R d) x (T x)) μ := by
    have hr := posterior_risk_cont hi
    have hme : Measurable (fun x => row K (R d) x (T x)) :=
      (measurable_const.mul ((hm.sub measurable_id).pow_const 2)).add (hr.measurable.comp hm)
    apply (row_int hh K).mono' hme.aestronglyMeasurable
    refine .of_forall fun x => ?_
    have hn : 0 ≤ row K (R d) x (T x) :=
      add_nonneg (mul_nonneg hk.le (sq_nonneg _)) (R_nn _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (ht x).1 _
  have hu := admissible_of_row hk hm (post_cont _) (Real.sqrt_nonneg _) (post_growth hi) hg
  refine ⟨T,ht,hu,?_⟩
  rw [J_row hh]
  exact integrated_excess (row_int hh K) hg ((cost_lower hk hu).trans_eq (J_row hu K))

def executed (U d : ℝ → ℝ) (w : ℝ × ℝ) := d (U w.1+w.2)
def same (μ : Measure ℝ) (U d V b : ℝ → ℝ) :=
  U =ᵐ[μ] V ∧ executed U d =ᵐ[μ.prod noise] executed V b

omit [IsProbabilityMeasure μ] in
theorem same_of_ae {U d : ℝ → ℝ} (hs : Measurable S) (hh : Measurable h)
    (hu : Measurable U) (hd : Measurable d) (h1 : S =ᵐ[μ] U) (h2 : h =ᵐ[volume] d) :
    same μ S h U d := by
  refine ⟨h1,?_⟩
  have hme : Measurable (executed S h) := by unfold executed; fun_prop
  have hme' : Measurable (executed U d) := by unfold executed; fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hme hme')).mpr
  filter_upwards [h1] with x hx
  have hea : h =ᵐ[Measure.map (fun z => S x+z) noise] d := by
    rw [noise,gaussianReal_map_const_add,zero_add]
    exact (gaussianReal_absolutelyContinuous _ one_ne_zero).ae_eq h2
  have he := ae_of_ae_map (measurable_const.add measurable_id).aemeasurable hea
  filter_upwards [he] with z hz
  change h (S x+z) = d (U x+z)
  rw [← hx]
  exact hz

omit [IsProbabilityMeasure μ] in
theorem same_cost {U d : ℝ → ℝ} (he : same μ S h U d) (K : ℝ) :
    J μ K S h = J μ K U d := by
  have e1 : (∫ x, (S x-x)^2 ∂μ) = ∫ x, (U x-x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he.1] with x hx
    rw [hx]
  have e2 : squareErr S h =ᵐ[μ.prod noise] squareErr U d := by
    have hz : S ∘ Prod.fst =ᵐ[μ.prod noise] U ∘ Prod.fst :=
      he.1.comp_tendsto Measure.quasiMeasurePreserving_fst.tendsto_ae
    filter_upwards [hz,he.2] with w hw hw'
    change ((S ∘ Prod.fst) w - executed S h w)^2 = ((U ∘ Prod.fst) w - executed U d w)^2
    rw [hw,hw']
  unfold J
  rw [e1,integral_congr_ae e2]

namespace Parameters
variable (p : Parameters)
instance : NullSingletonClass p.source :=
  ⟨fun x => gaussianReal_absolutelyContinuous 0 p.Vpos (measure_singleton x)⟩

theorem exact_optimal_rep {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (ho : p.cost S h = p.optimum) :
    ∃ r, p.F r = p.optimum ∧ same p.source S h (p.T r) (p.d r) := by
  have hc : p.cost S h ≤ p.k^2*p.σ^2 :=
    ho.le.trans ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2)
  obtain ⟨r,hd,hf,hb,hh⟩ := p.represented ha hc
  have hl := (p.decoded r).2.2
  have he : p.cost S h = p.cost S (post (p.source.map S)) :=
    le_antisymm (ho.le.trans (hl.trans (hf.ge.trans hb))) hh
  have hd' : h =ᵐ[volume] p.d r := by
    rw [hd]
    exact (refit_eq p.source_moment.1 ha _).mp he
  have hu : Admissible p.source S (p.d r) := by
    rw [hd]
    exact fitted_admissible p.source_moment.1 ha
  have hv := (p.decoded r).1
  have hc' : p.cost S (p.d r) ≤ p.cost (p.T r) (p.d r) := by
    have hs : p.cost S (p.d r) ≤ p.cost S h := by rw [hd]; exact hh
    exact hs.trans (ho.le.trans hl)
  have hj := (J_row hu (p.k^2)).ge.trans (hc'.trans (J_row hv _).le)
  have hs := optimal_identification p.Kpos (fun x => (p.signal_last r x).1)
    (row_int hu _) (row_int hv _) hj
  exact ⟨r,le_antisymm (hb.trans (hh.trans ho.le)) (hl.trans hf.ge),
    same_of_ae ha.sig ha.recv hv.sig hv.recv hs hd'⟩

theorem best_iff (r : Bits) : (∀ s, p.F r ≤ p.F s) ↔ p.F r = p.optimum := by
  constructor
  · intro hr
    refine le_antisymm (p.below_optimum ?_) ((p.decoded r).2.2.trans (p.decoded r).2.1)
    intro S h ha
    obtain ⟨s,hs⟩ := p.every_competitor ha
    exact (hr s).trans hs
  · intro hr s
    exact hr.le.trans ((p.decoded s).2.2.trans (p.decoded s).2.1)

/-- All optimal pairs modulo their executed actions, without finite tests. -/
theorem optimal_streams {S h : ℝ → ℝ} (ha : Admissible p.source S h) :
    p.cost S h = p.optimum ↔ ∃ r, same p.source S h (p.T r) (p.d r) ∧ (∀ s, p.F r ≤ p.F s) := by
  constructor
  · intro ho
    obtain ⟨r,hr,he⟩ := p.exact_optimal_rep ha ho
    exact ⟨r,he,(p.best_iff r).mpr hr⟩
  · rintro ⟨r,he,hr⟩
    exact (same_cost he _).trans (le_antisymm
      ((p.decoded r).2.1.trans ((p.best_iff r).mp hr).le) (p.decoded r).2.2)

/-- Corollary 4.4 assuming the uniform scores (the Data.err field). -/
theorem tests_iff (d : Data) (hf : d.F = p.F) {S h : ℝ → ℝ} (ha : Admissible p.source S h) :
    p.cost S h = p.optimum ↔ ∃ r, same p.source S h (p.T r) (p.d r) ∧ ∀ q, d.pass q r := by
  rw [p.optimal_streams ha]
  simp_rw [d.all_tests,Data.best,hf]
end Parameters
end Wits.Gaussian
