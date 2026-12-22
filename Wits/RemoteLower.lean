/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteIncrement

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {p : Parameters} {T h : ℝ → ℝ}

theorem lower_square {d u x v z : ℝ} (hd : 0 < d) (hd' : d ≤ 0.0402)
    (_hu : 0 ≤ u) (hx : x ∈ Ico u (u+1)) (hv : |v-x| ≤ cone d*x) :
    (v-(u+z))^2 ≤ 1.01*(cone d)^2*u^2+202*(4+z^2) := by
  have hc : 0 < cone d := by unfold cone;positivity
  have hc' : cone d ≤ 1 := by unfold cone;linarith
  have hl : |v-(u+z)| ≤ cone d*u+(2+|z|) := by
    rw [show v-(u+z) = (v-x)+(x-u)-z by ring]
    apply (abs_sub _ _).trans
    have h1 := abs_add_le (v-x) (x-u)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    linarith only [h1,hv,hx.2,hc',mul_le_mul_of_nonneg_left hx.2.le hc.le]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h2
  linarith only [h2,sq_nonneg (cone d*u-100*(2+|z|)),sq_nonneg (|z|-2),sq_abs z]

theorem lower_point (hp : Policy p T h) (hd : rate p ≤ 0.0402) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ x ≥ u, |T x - x| ≤ cone (rate p)*x) (z : ℝ) :
    Real.log p.maxDensity - rate p*(u+1)^2/2 - 0.505*cone (rate p)^2*u^2 - 101*(4+z^2) ≤
      Real.log (Z (p.source.map T) (u+z)) := by
  let A := -(1.01*cone (rate p)^2*u^2 + 202*(4+z^2))/2
  let c := Real.exp A
  have h0 : 0 < c := Real.exp_pos _
  have hi : Integrable (fun x => W (u+z) (T x)) p.source := by
    letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
    exact (Zint (p.source.map T) (u+z)).comp_measurable hp.adm.sig
  have hm : p.maxDensity * Real.exp (-rate p*(u+1)^2/2)*c ≤ Z (p.source.map T) (u+z) := by
    rw [Z,integral_map hp.adm.sig.aemeasurable (Wcont _).aestronglyMeasurable]
    apply (mul_le_mul_of_nonneg_right (unit_mass p hu) h0.le).trans
    rw [← smul_eq_mul,← integral_indicator_const c measurableSet_Ico]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ico) hi
    intro x
    by_cases hx : x ∈ Ico u (u+1)
    · rw [indicator_of_mem hx]
      exact Real.exp_le_exp.mpr (by unfold A;linarith only [lower_square (z := z) (rate_pos p) hd hu hx (hc x hx.1)])
    rw [indicator_of_notMem hx]
    exact (Wpos _ _).le
  have hg : 0 < p.maxDensity := by have := p.hs;unfold maxDensity;positivity
  apply le_trans _ (Real.log_le_log (by positivity) hm)
  rw [Real.log_mul (by positivity) h0.ne',Real.log_mul hg.ne' (by positivity),Real.log_exp]
  unfold c A
  rw [Real.log_exp]
  linarith

theorem lower_average (hp : Policy p T h) (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) (c : ℝ) :
    ∀ᶠ u : ℝ in atTop, -0.521*rate p*u^2 < c + logMean (p.source.map T) u := by
  have h0 := rate_pos p
  obtain ⟨B,hB⟩ := eventually_atTop.mp (tail_cone hp hk hd)
  have hd' : 0 < 0.521*rate p-rate p/2-0.505*(cone (rate p))^2 := by
    unfold cone
    linarith only [mul_le_mul_of_nonneg_left hd h0.le,h0]
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (0:ℝ),
    quadratic_wins hd' (rate p) (rate p/2+505-Real.log p.maxDensity-c)] with u hu hu0 hw
  let a := Real.log p.maxDensity-rate p*(u+1)^2/2-0.505*cone (rate p)^2*u^2
  have hi : Integrable (fun z : ℝ => 4+z^2) noise := (integrable_const _).add unit_second.1
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
  have hh := integral_mono ((integrable_const a).sub (hi.const_mul 101))
    (log_int (signal_moment p.source_moment.1 hp.adm).2.1 u)
    (fun z => lower_point hp hd hu0 (fun x hx => (hB x (hu.trans hx)).2.1) z)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const _) (hi.const_mul 101),integral_const_mul,
    integral_add (integrable_const _) (show Integrable (fun z : ℝ => z^2) noise from unit_second.1),
    show (∫ z : ℝ, z^2 ∂noise) = 1 from unit_second.2] at hh
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,a] at hh
  unfold logMean
  linarith only [hh,hw]
end Wits.Gaussian.Remote
