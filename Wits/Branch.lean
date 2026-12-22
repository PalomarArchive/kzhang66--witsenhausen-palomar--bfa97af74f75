/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Regular
public import Wits.AnalyticRisk
public import Wits.Centering

@[expose] public section
/- Pointwise geometry for every right-continuous optimal representative.
   The set of points with positive mass in each open neighbourhood is
   the usual topological support. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Dual
set_option maxHeartbeats 850000
variable {K : ℝ} {R T : ℝ → ℝ}
def supports (μ : Measure ℝ) (v : ℝ) := ∀ U : Set ℝ, IsOpen U → v ∈ U → μ U ≠ 0
def inverseState (K : ℝ) (R : ℝ → ℝ) (v : ℝ) := v+(2*K)⁻¹*deriv R v

theorem inverse_state (hk : 0 < K) (ha : ∀ z, AnalyticAt ℝ R z) {x v : ℝ}
    (h : Opt K R x v) : inverseState K R v = x := by
  have he := stationary h (ha v).differentiableAt.hasDerivAt
  unfold inverseState
  field_simp
  linarith

theorem analytic_state (K : ℝ) (ha : ∀ z, AnalyticAt ℝ R z) (z : ℝ) :
    AnalyticAt ℝ (inverseState K R) z :=
  analyticAt_id.add (analyticAt_const.mul (ha z).deriv)

theorem branches (hk : 0 < K) (ha : ∀ z, AnalyticAt ℝ R z)
    (ht : ∀ x, Last K R x (T x)) (a b : ℝ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∈ Icc a b, x ∉ E → AnalyticAt ℝ T x ∧ 0 < deriv T x := by
  have hc := continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
  have hm : Monotone T := monotone_iff_forall_lt.mpr
    (fun x y h => ordered hk h (ht x).1 (ht y).1)
  exact finite_bad (analytic_state K ha) (fun x => inverse_state hk ha (ht x).1) hm
    (right_continuous hk hc ht)
    (fun x => inverse_state hk ha (least_trace hk hc (fun z => (ht z).1) x).1) a b

theorem contact_support (hk : 0 < K) (ha : ∀ z, AnalyticAt ℝ R z)
    (ht : ∀ x, Opt K R x (T x)) (hm : Measurable T)
    {μ : Measure ℝ} {v : ℝ} (hv : supports (μ.map T) v) : bic K R v = H K R v := by
  apply contact hk ht (x := inverseState K R v)
  intro w
  by_contra! h
  have hc : Continuous R := continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
  have hd : Continuous (inverseState K R) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_state K ha z).continuousAt
  let U := {z | row K R (inverseState K R z) w < row K R (inverseState K R z) z}
  have hu : IsOpen U := isOpen_lt (by unfold row;fun_prop) (by unfold row;fun_prop)
  apply hv U hu h
  rw [Measure.map_apply hm hu.measurableSet]
  have he : T ⁻¹' U = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro x hx
    change row K R (inverseState K R (T x)) w < row K R (inverseState K R (T x)) (T x) at hx
    rw [inverse_state hk ha (ht x)] at hx
    exact not_lt_of_ge (ht x w) hx
  rw [he,measure_empty]
end Wits.Dual

namespace Wits.Gaussian.Parameters
open Search Dual
variable (p : Parameters) {S h : ℝ → ℝ}
set_option maxHeartbeats 1200000

theorem right_rep (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hr : ∀ x, Tendsto S (𝓝[>] x) (𝓝 (S x))) :
    ∃ r, S = p.T r ∧ p.fit S = p.d r ∧ p.cost (p.T r) (p.d r) = p.optimum := by
  obtain ⟨r,hf,he⟩ := p.exact_optimal_rep ha ho
  obtain ⟨_,hu,hl⟩ := p.decoded r
  have hc := le_antisymm (hu.trans hf.le) hl
  have hs : S = p.T r := by
    funext x
    apply tendsto_nhds_unique_of_frequently_eq (hr x)
      (right_continuous p.Kpos (p.decoded_smooth r).1.continuous (p.signal_last r) x)
    intro hbad
    obtain ⟨u,hu',hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbad
    have hz : p.source (Ioo x u) = 0 := measure_mono_null hsub (ae_iff.mp he.1)
    have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
    exact not_le_of_gt (sub_pos.mpr (show x < u from hu')) hz'
  refine ⟨r,hs,?_,hc⟩
  rw [hs]
  exact (p.optimal_receiver hc).symm

theorem lemma_2_2 (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hr : ∀ x, Tendsto S (𝓝[>] x) (𝓝 (S x))) :
    let K := p.k^2
    let Q := R (p.fit S)
    (∫ x, S x ∂p.source) = 0 ∧ Real.sqrt (∫ u, u^2 ∂p.source.map S) ≤ 2*p.σ ∧
    (∀ x, |S x| ≤ 2*|x|+2*p.σ) ∧ StrictMono S ∧ Tendsto S atTop atTop ∧ Tendsto S atBot atBot ∧
    (∀ a b : ℝ, ∃ E : Set ℝ, E.Finite ∧ ∀ x ∈ Icc a b, x ∉ E → AnalyticAt ℝ S x ∧ 0 < deriv S x) ∧
    (∀ x, HasDerivWithinAt (Phi K Q) (S x) (Ioi x) x) ∧
    (∀ v, supports (p.source.map S) v → bic K Q v = H K Q v) ∧
    ∀ c v, v ∈ Icc (sSup (S '' Iio c)) (S c) →
      let a := sSup (S '' Iio c)
      let b := S c
      (∃ t ∈ Icc (0:ℝ) 1, v = (1-t)*a+t*b ∧ bic K Q v = (1-t)*H K Q a+t*H K Q b) ∧
      p.excess (p.fit S) c v = H K Q v-bic K Q v := by
  obtain ⟨r,hs,hd,hc⟩ := p.right_rep ha ho hr
  dsimp only
  rw [hd,hs]
  have hdec := (p.decoded r).1
  have ha' : ∀ v, AnalyticAt ℝ (R (p.d r)) v :=
    risk_analytic (trial_cont _ _) (by have := p.hs; positivity) (trial_bound p.hs (profile r))
  have hc' := (p.decoded_smooth r).1.continuous
  have ht := p.signal_last r
  have hu := chosen_unbounded p.Kpos (fun x => (ht x).1)
  refine ⟨p.centered hdec hc,p.signal_norm hdec (hc.le.trans
    ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2)),
    fun x => p.optimal_growth hdec hc (ht x).1,p.strict_decoded r,hu.1,hu.2,
    branches p.Kpos ha' ht, right_derivative p.Kpos hc' ht,
    fun _ hv => contact_support p.Kpos ha' (fun x => (ht x).1) hdec.sig hv,?_⟩
  intro c v hv
  rw [excess,p.minimum_eq]
  exact jump_chord p.Kpos hc' ht c v hv
end Wits.Gaussian.Parameters
