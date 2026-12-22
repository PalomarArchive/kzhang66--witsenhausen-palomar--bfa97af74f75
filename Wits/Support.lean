/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Branch
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
/- Paragraph immediately following Lemma 2.2.
A bounded gap is an open interval missing the support with both endpoints in it. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Dual
set_option maxHeartbeats 1000000
variable {μ : Measure ℝ} {T : ℝ → ℝ}

def boundedGap (μ : Measure ℝ) (a b : ℝ) :=
  a < b ∧ supports μ a ∧ supports μ b ∧ ∀ v ∈ Ioo a b, ¬ supports μ v

theorem trace_support (hμ : ∀ a b : ℝ, a < b → μ (Ioo a b) ≠ 0)
    (hm : Monotone T) (hr : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))) (c : ℝ) :
    supports (μ.map T) (sSup (T '' Iio c)) ∧ supports (μ.map T) (T c) := by
  constructor
  · intro U hu hv hz
    obtain ⟨l,hl,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      ((hm.tendsto_nhdsLT c) (hu.mem_nhds hv))
    rw [Measure.map_apply hm.measurable hu.measurableSet] at hz
    exact hμ l c hl (measure_mono_null hs hz)
  · intro U hu hv hz
    obtain ⟨l,hl,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hr c) (hu.mem_nhds hv))
    rw [Measure.map_apply hm.measurable hu.measurableSet] at hz
    exact hμ c l hl (measure_mono_null hs hz)

theorem gap_at (hμ : ∀ a b : ℝ, a < b → μ (Ioo a b) ≠ 0)
    (hm : Monotone T) (hr : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))) {c : ℝ}
    (hj : sSup (T '' Iio c) < T c) : boundedGap (μ.map T) (sSup (T '' Iio c)) (T c) := by
  obtain ⟨ha,hb⟩ := trace_support hμ hm hr c
  refine ⟨hj,ha,hb,?_⟩
  intro v hv h
  apply h (Ioo (sSup (T '' Iio c)) (T c)) isOpen_Ioo hv
  rw [Measure.map_apply hm.measurable measurableSet_Ioo]
  apply measure_mono_null _ (measure_empty (μ := μ))
  intro x hx
  rcases lt_or_ge x c with h'|h'
  · exact False.elim (not_lt_of_ge (le_csSup (hm.map_bddAbove bddAbove_Iio)
      (show T x ∈ T '' Iio c from ⟨x,h',rfl⟩)) hx.1)
  exact False.elim (not_lt_of_ge (hm h') hx.2)

theorem gap_iff (hμ : ∀ a b : ℝ, a < b → μ (Ioo a b) ≠ 0)
    (hm : Monotone T) (hr : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x)))
    (ht : Tendsto T atTop atTop) (hb : Tendsto T atBot atBot) (a b : ℝ) :
    boundedGap (μ.map T) a b ↔ a < b ∧ ∃ c, sSup (T '' Iio c) = a ∧ T c = b := by
  constructor
  · rintro ⟨hab,ha,hb',hn⟩
    let A := {x | T x ≤ a}
    let c := sSup A
    have hA : A.Nonempty := (hb.eventually (eventually_le_atBot a)).exists
    have hB : BddAbove A := by
      obtain ⟨z,hz⟩ := (ht.eventually (eventually_gt_atTop a)).exists
      exact ⟨z,fun x hx => le_of_not_gt fun h =>
        not_lt_of_ge (show T x ≤ a from hx) (hz.trans_le (hm h.le))⟩
    have hl : sSup (T '' Iio c) ≤ a := by
      apply csSup_le (nonempty_Iio.image _)
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hA hx
      exact (hm hxy.le).trans hy
    have hu : b ≤ T c := by
      apply ge_of_tendsto (hr c)
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_contra! h
      have hl' : a < T x := lt_of_not_ge fun hg =>
        not_lt_of_ge (le_csSup hB (show x ∈ A from hg)) hx
      exact hn (T x) ⟨hl',h⟩ (trace_support hμ hm hr x).2
    have g := gap_at hμ hm hr ((hl.trans_lt hab).trans_le hu)
    exact ⟨hab,c,le_antisymm hl (le_of_not_gt fun h =>
      g.2.2.2 a ⟨h,hab.trans_le hu⟩ ha),le_antisymm (le_of_not_gt fun h =>
      g.2.2.2 b ⟨hl.trans_lt hab,h⟩ hb') hu⟩
  rintro ⟨hab,c,rfl,rfl⟩
  exact gap_at hμ hm hr hab
end Wits.Dual

namespace Wits.Gaussian.Parameters
open Search Dual
set_option maxHeartbeats 900000
variable (p : Parameters) {S h : ℝ → ℝ}

theorem signal_ac (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum) :
    p.source.map S ≪ volume := by
  obtain ⟨r,_,he⟩ := p.exact_optimal_rep ha ho
  rw [Measure.map_congr he.1]
  have ha' : ∀ v, AnalyticAt ℝ (R (p.d r)) v :=
    risk_analytic (trial_cont _ _) (by have := p.hs; positivity) (trial_bound p.hs (profile r))
  have hd : Differentiable ℝ (inverseState (p.k^2) (R (p.d r))) :=
    fun v => (analytic_state _ ha' v).differentiableAt
  apply Measure.AbsolutelyContinuous.mk
  intro U hu hz
  rw [Measure.map_apply (p.decoded r).1.sig hu]
  apply gaussianReal_absolutelyContinuous 0 p.Vpos
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (hd.differentiableOn) hz)
  exact fun x hx => ⟨p.T r x,hx, inverse_state p.Kpos ha' (p.signal_last r x).1⟩

theorem signal_gaps (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hr : ∀ x, Tendsto S (𝓝[>] x) (𝓝 (S x))) (a b : ℝ) :
    boundedGap (p.source.map S) a b ↔ a < b ∧ ∃ c, sSup (S '' Iio c) = a ∧ S c = b := by
  obtain ⟨_,_,_,hm,ht,hb,_⟩ := p.lemma_2_2 ha ho hr
  apply gap_iff _ hm.monotone hr ht hb
  intro u v huv hz
  have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
  exact not_le_of_gt (sub_pos.mpr huv) hz'
end Wits.Gaussian.Parameters
