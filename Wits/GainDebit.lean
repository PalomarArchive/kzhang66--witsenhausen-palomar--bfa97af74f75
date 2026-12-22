/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainPair
public import Wits.GainBarrier
public import Wits.GainCross

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
variable {p : Parameters} {S h w : ℝ → ℝ} {L l r : ℝ}

theorem gain_signal (hL : 0 ≤ L) (hl : gain L S) :
    Continuous S ∧ ∀ x y, |S x-S y| ≤ (1+L)*|x-y| := by
  have hh (x y : ℝ) : |S x-S y| ≤ (1+L)*|x-y| := by
    have ht := abs_add_le ((S x-x)-(S y-y)) (x-y)
    rw [show (S x-x)-(S y-y)+(x-y) = S x-S y by ring] at ht
    linarith only [ht,hl x y]
  have hp : LipschitzWith (Real.toNNReal (1+L)) S := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
    exact hh x y
  exact ⟨hp.continuous,hh⟩

theorem weighted_debit (ha : Admissible p.source S h) (hc : Continuous S)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (hw : Continuous w) (hn : ∀ v, 0 ≤ w v)
    (hg : ∀ x v u, Opt (p.k^2) (R (p.fit S)) x u →
      w v ≤ row (p.k^2) (R (p.fit S)) x v-row (p.k^2) (R (p.fit S)) x u)
    (hl : -6 ≤ l) (hr : r ≤ 6) (hlr : l < r) :
    0.038*(∫ t in l..r, w (S t)) ≤ p.cost S (p.fit S) - p.optimum := by
  obtain ⟨T,hT,hT',he⟩ := excess_formula p.Kpos p.source_moment.1 ha
  let C := fun t => row (p.k^2) (R (p.fit S)) t (S t) - row (p.k^2) (R (p.fit S)) t (T t)
  have hf : Admissible p.source S (p.fit S) := fitted_admissible p.source_moment.1 ha
  have hi : Integrable C p.source := (row_int hf _).sub (row_int hT' _)
  have h1 (x) : w (S x) ≤ C x := hg _ _ _ (hT x).1
  obtain ⟨hi',he'⟩ := to_density hi
  have hnn : 0 ≤ᵐ[volume] (fun x => dens p x*C x) :=
    .of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg ..) ((hn _).trans (h1 x))
  have h2 : (∫ t in l..r, 0.038*w (S t)) ≤ ∫ t in l..r, dens p t*C t := by
    rw [intervalIntegral.integral_of_le hlr.le,intervalIntegral.integral_of_le hlr.le]
    apply setIntegral_mono_on
      ((show Continuous (fun t => 0.038*w (S t)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) hi'.integrableOn measurableSet_Ioc
    intro t ht
    have ht' : t ∈ Icc (-6:ℝ) 6 := ⟨hl.trans ht.1.le,ht.2.trans hr⟩
    exact mul_le_mul (strip_density hs hs' ht') (h1 t) (hn _) (gaussianPDFReal_nonneg ..)
  rw [intervalIntegral.integral_of_le hlr.le (f := fun t => dens p t*C t),intervalIntegral.integral_const_mul] at h2
  exact h2.trans ((setIntegral_le_integral hi' hnn).trans (he'.le.trans he))

theorem small_cost_gain (ha : Admissible p.source S h)
    (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (hL : 0 ≤ L) (hl : gain L S) (hu : p.cost S (p.fit S) ≤ 0.17) :
    0.038*0.45 ≤ (p.cost S (p.fit S)-p.optimum)*(1+L) := by
  obtain ⟨hc,hg⟩ := gain_signal hL hl
  obtain ⟨x,hx,he⟩ := cheap_pair ha hc hs hs' hu
  obtain ⟨hab,hprice⟩ := expensive_chord ha hk hk' he
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have h0 : Continuous (R (p.fit S)) := posterior_risk_cont (signal_moment p.source_moment.1 ha).2.1
  obtain ⟨w,hw,hn,hw',hw''⟩ := chord_weight hab h0 (p.k^2)
  have hd := weighted_debit ha hc hs hs' hw hn hw' hx.1.le (by linarith [hx.2] : x+6 ≤ 6) (by linarith)
  have hh := crossing hc hg hw hn (by linarith : x < x+6)
  have hh' := (hprice.trans_le hw'').trans_le hh
  linarith only [hh',mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1+L)]

end Wits.Gaussian.Gain
