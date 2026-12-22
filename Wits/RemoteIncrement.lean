/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteLog

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- A finite difference of the noise-averaged log density. No exchange
   of a derivative with a possibly unbounded logarithm is needed. -/
variable {p : Parameters} {T h : ℝ → ℝ}

theorem log_step (hp : Policy p T h) {u v q : ℝ}
    (huv : u ≤ v) (hq : 0 < q) (hr : R h u ≤ q^2) :
    logMean (p.source.map T) u - logMean (p.source.map T) v ≤
      (v-u)*q+(v-u)^2/2 := by
  let μ := p.source.map T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
  have hμ : Integrable (fun t : ℝ => t^2) μ := (signal_moment p.source_moment.1 hp.adm).2.1
  have hi : Integrable (fun z => (u-h (u+z))^2) noise := R_integrable
    (by rw [hp.fit];exact post_cont _) (by have := p.hs;positivity : 0 ≤ 2*p.σ) hp.recv u
  have h1 := hi.mul_const (1/(2*q))
  have h2 := h1.add (integrable_const (q/2))
  have h3 := h2.add centered_noise.1
  have h4 := h3.const_mul (v-u)
  have h5 := h4.add (integrable_const ((v-u)^2/2))
  unfold logMean
  rw [← integral_sub (log_int hμ u) (log_int hμ v)]
  refine (integral_mono ((log_int hμ u).sub (log_int hμ v)) h5 ?_).trans ?_
  · intro z
    have hs := log_tangent μ (show u+z ≤ v+z by linarith)
    rw [show v+z-(u+z) = v-u by ring] at hs
    apply hs.trans
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huv)
    simp only [Pi.add_apply,show post μ = h from hp.fit.symm]
    have hh : u-h (u+z) ≤ (u-h (u+z))^2*(1/(2*q))+q/2 := by
      rw [← mul_div_assoc,mul_one,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (u-h (u+z)-q)]
    linarith only [hh]
  simp only [Pi.add_apply] at *
  erw [integral_add h4 (integrable_const _),integral_const_mul,integral_add h2 centered_noise.1,
    centered_noise.2,integral_add h1 (integrable_const _),integral_mul_const]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,add_zero]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huv)
  change R h u*(1/(2*q))+q/2 ≤ q
  rw [← mul_div_assoc,mul_one,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith

theorem step_on_graph (hp : Policy p T h) (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) :
    ∀ᶠ x : ℝ in atTop, 0 < T x ∧
      ∀ v ≥ T x, logMean (p.source.map T) (T x) - logMean (p.source.map T) v ≤
        (v-T x)*(0.22*rate p*T x)+(v-T x)^2/2 := by
  filter_upwards [tail_cone hp hk hd,eventually_gt_atTop (0:ℝ)] with x hx h
  have hd0 := rate_pos p
  have hDx : (1-cone (rate p))*x ≤ T x := by linarith only [(abs_le.mp hx.2.1).1]
  have ht := (mul_pos (by unfold cone;linarith : 0 < 1-cone (rate p)) h).trans_le hDx
  refine ⟨ht,fun v hv => ?_⟩
  have h0 := (Tail.constants hd0 hd hk).2.2.1
  have hl : p.k*cone (rate p) ≤ 0.22*rate p*(1-cone (rate p)) :=
    ((div_lt_iff₀ (by unfold cone;linarith : 0 < 1-cone (rate p))).mp h0).le
  have hq : 0 < p.k * cone (rate p)*x := by have := p.hk;unfold cone;positivity
  apply (log_step hp hv hq hx.2.2).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hv)
  exact (mul_le_mul_of_nonneg_right hl h.le).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hDx (by positivity)))
end Wits.Gaussian.Remote
