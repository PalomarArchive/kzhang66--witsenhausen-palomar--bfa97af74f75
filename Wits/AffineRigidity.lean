/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PaperConstruction

@[expose] public section
/- Eqs. (6.1), (6.2). The inverse state map is analytic on the whole
   line. Even agreement almost everywhere with an affine formula on
   a single open interval gives an identity on the entire line. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Dual
set_option maxHeartbeats 1200000
variable (p : Parameters)

theorem signal_analytic_risk (r : Bits) (v : ℝ) : AnalyticAt ℝ (R (p.d r)) v :=
  risk_analytic (trial_cont _ _) (by have := p.hs; positivity) (trial_bound p.hs (profile r)) v

theorem branch_conditions {T : ℝ → ℝ} (h : T ∈ p.canonical) (x : ℝ) :
    2*p.k^2*(T x-x) + deriv (R (p.fit T)) (T x) = 0 ∧
    row (p.k^2) (R (p.fit T)) x (sSup (T '' Iio x)) =
      row (p.k^2) (R (p.fit T)) x (T x) := by
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream h
  rw [(p.in_canonical hr).2]
  have ho := (p.signal_last r x).1
  have hl := (least_trace p.Kpos (p.decoded_smooth r).1.continuous
    (T := p.T r) (fun z => (p.signal_last r z).1) x).1
  exact ⟨by linarith [stationary ho (p.signal_analytic_risk r _).differentiableAt.hasDerivAt],
    le_antisymm (hl _) (ho _)⟩

theorem interval_identity {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {l u : ℝ}
    (hl : l < u) (he : ∀ᵐ x ∂p.source, x ∈ Ioo l u → f x = x) :
    ∀ x, f x = x := by
  have h : ∃ᶠ x in 𝓝[≠] l, f x = x := by
    intro hn
    obtain ⟨t,ht,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsGT_le_nhdsNE l hn)
    have hz : p.source (Ioo l (min u t)) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp he)
      intro z hz
      obtain ⟨hz1,hz2⟩ := hz
      exact fun hh => hsub ⟨hz1,(lt_min_iff.mp hz2).2⟩ (hh ⟨hz1,(lt_min_iff.mp hz2).1⟩)
    have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz'
    exact not_le_of_gt (sub_pos.mpr (lt_min hl ht)) hz'
  exact congrFun (hf.eq_of_frequently_eq analyticOnNhd_id h)

theorem affine_identity {r : Bits} {l u a b : ℝ} (hl : l < u)
    (he : ∀ᵐ x ∂p.source, x ∈ Ioo l u → p.T r x = a+b*x) :
    ∀ x, p.T r x = a+b*x := by
  let G := inverseState (p.k^2) (R (p.d r))
  have hx (x : ℝ) : G (p.T r x) = x :=
    inverse_state p.Kpos (p.signal_analytic_risk r) (p.signal_last r x).1
  have hf : AnalyticOnNhd ℝ (fun x => G (a+b*x)) univ := by
    intro x _
    have ha : AnalyticAt ℝ (fun t => a+b*t) x :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (analytic_state _ (p.signal_analytic_risk r) _).comp ha
  have hg : ∀ x, G (a+b*x) = x := by
    apply p.interval_identity hf hl
    filter_upwards [he] with x h
    intro ht
    rw [← h ht,hx]
  have hb : b ≠ 0 := by
    intro h
    have h1 := hg 1
    have h0 := hg 0
    simp only [h,zero_mul,add_zero] at h1 h0
    exact zero_ne_one (h0.symm.trans h1)
  intro x
  have hq := hg ((p.T r x-a)/b)
  rw [mul_div_cancel₀ _ hb,add_sub_cancel,hx] at hq
  rw [mul_comm,(eq_div_iff hb).mp hq]
  ring

theorem affine_rigidity {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (ho : p.cost S h = p.optimum) {l u a b : ℝ} (hl : l < u)
    (he : ∀ᵐ x ∂p.source, x ∈ Ioo l u → S x = a+b*x) :
    a = 0 ∧ 0 < b ∧ S =ᵐ[p.source] (fun x => b*x) := by
  obtain ⟨r,_,hr⟩ := p.exact_optimal_rep ha ho
  have hx : ∀ x, p.T r x = a+b*x := p.affine_identity (r := r) hl (by
    filter_upwards [he,hr.1] with x h1 h2
    exact fun t => h2.symm.trans (h1 t))
  have heq : S =ᵐ[p.source] (fun x => a+b*x) := hr.1.trans (.of_forall hx)
  have hb := p.strict_decoded r (show (0:ℝ) < 1 by norm_num)
  rw [hx,hx,mul_one,mul_zero,add_zero] at hb
  have hi : Integrable (fun x : ℝ => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      p.source_moment.1).integrable (by norm_num)
  have hc := p.centered ha ho
  rw [integral_congr_ae heq,integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul,p.source_mean] at hc
  simp at hc
  exact ⟨hc,by linarith,by simpa only [hc,zero_add] using heq⟩
end Wits.Gaussian.Parameters
