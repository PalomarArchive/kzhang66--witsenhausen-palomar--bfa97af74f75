/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineState

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
open Central
theorem interval_mass (ht : T ∈ p.canonical) (ha : supports (p.source.map T) a)
    (hb : supports (p.source.map T) b) :
    (p.source.map T).real (Ioc a b) = p.source.real (Ioc (state p T a) (state p T b)) := by
  rw [measureReal_def,Measure.map_apply ht.1.sig measurableSet_Ioc,← measureReal_def]
  apply measureReal_congr
  have hn (y : ℝ) : ∀ᵐ x ∂p.source, x ≠ y := by
    rw [ae_iff]
    simp
  filter_upwards [hn (state p T a),hn (state p T b)] with x hx hy
  change (a < T x ∧ T x ≤ b) ↔ (state p T a < x ∧ x ≤ state p T b)
  rw [← not_le,← not_le (a := x),threshold ht ha hx,threshold ht hb hy]

theorem source_interval (p : Parameters) (a b : ℝ) :
    p.source.real (Ioc a b) = ∫ x in Ioc a b, dens p x := by
  rw [←integral_indicator_one measurableSet_Ioc,source,
    integral_gaussianReal_eq_integral_smul p.Vpos,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc a b <;> simp [hx,dens]

theorem source_analytic (p : Parameters) (x : ℝ) : AnalyticAt ℝ (dens p) x := by
  unfold dens gaussianPDFReal
  apply AnalyticAt.mul analyticAt_const
  simp_rw [div_eq_mul_inv]
  exact (((((analyticAt_id.sub analyticAt_const).pow 2).neg).mul analyticAt_const).rexp)

def signalDensity (p : Parameters) (T : ℝ → ℝ) (v : ℝ) :=
  dens p (state p T v) * deriv (state p T) v

theorem signal_density_analytic (ht : T ∈ p.canonical) (v : ℝ) :
    AnalyticAt ℝ (signalDensity p T) v := by
  have h := (analytic_recovery ht v).1
  exact ((source_analytic p _).comp h).mul h.deriv

/- In fact both endpoints in the support suffice for this oriented substitution identity.
   It does not claim pointwise nonnegativity of the analytic expression across a gap. -/
theorem signal_interval (ht : T ∈ p.canonical) (ha : supports (p.source.map T) a)
    (hb : supports (p.source.map T) b) (hab : a ≤ b) :
    (p.source.map T).real (Ioc a b) = ∫ v in Ioc a b, signalDensity p T v := by
  have h (x : ℝ) := (analytic_recovery ht x).1
  have h1 : Continuous (deriv (state p T)) :=
    continuous_iff_continuousAt.mpr fun x => (h x).deriv.continuousAt
  have h2 : Continuous (dens p) :=
    continuous_iff_continuousAt.mpr fun x => (source_analytic p x).continuousAt
  have he := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b)
    (fun x _ => (h x).differentiableAt.hasDerivAt) h1.continuousOn h2
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le (state_mono ht ha hb hab)] at he
  rw [interval_mass ht ha hb,source_interval]
  exact he.symm
end Inline

end Wits.Gaussian.V11
