/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteUpper
public import Wits.RemoteLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- The potential drops over an interior subinterval of (s,2s).
   A strict drop between two states forces a fixed relative separation. -/
def ell (μ : Measure ℝ) (u : ℝ) := ∫ z, Real.log (density μ (u+z)) ∂noise
def potential (μ : Measure ℝ) (d v : ℝ) := ell μ v + 0.39125*d*v^2

theorem ell_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x^2) μ) (v : ℝ) :
    ell μ v = Real.log unitFactor + logMean μ v := by
  have hf (z : ℝ) : Real.log (density μ (v+z)) = Real.log unitFactor+Real.log (Z μ (v+z)) :=
    by rw [density_eq,Real.log_mul norm_pos.ne' (Zpos _ _).ne']
  simp_rw [ell,hf,integral_add (integrable_const _) (log_int hi v)]
  simp [logMean]

theorem tail_log {p : Parameters} {T h : ℝ → ℝ} (hp : Policy p T h)
    (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) :
    ∀ᶠ u : ℝ in atTop, -0.521*rate p*u^2 < ell (p.source.map T) u ∧
      ell (p.source.map T) u < -0.430*rate p*u^2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
  simp_rw [ell_eq (signal_moment p.source_moment.1 hp.adm).2.1]
  exact (lower_average hp hk hd _).and (upper_average hp hk hd _)

theorem strict_drop {μ : Measure ℝ} {d u v : ℝ} (hd : 0 < d) (hu : 0 < u)
    (hv : 0 < v) (h1 : u ≤ 0.544*v) (h2 : -0.521*d*u^2 < ell μ u)
    (h3 : ell μ v < -0.430*d*v^2) : potential μ d v < potential μ d u := by
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h1 2) hd.le
  unfold potential
  linarith only [h4,h2,h3,mul_pos hd (sq_pos_of_pos hv)]

theorem separation {μ : Measure ℝ} {d u v : ℝ} (hd : 0 < d)
    (hl : u ≤ v) (h : potential μ d v < potential μ d u)
    (he : ell μ u - ell μ v ≤ (v-u)*(0.22*d*u)+(v-u)^2/2) :
    1.125*d*((u+v)/2) < v-u := by
  by_contra! hh
  unfold potential at h
  linarith only [h,he,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hl),
    mul_nonneg hd.le (sq_nonneg (v-u))]

theorem ratio_inside {d s u v : ℝ} (hd : d ≤ 0.0402) (hs : 0 ≤ s)
    (h1 : |u-1.001*s| ≤ cone d*(1.001*s)) (h2 : |v-1.999*s| ≤ cone d*(1.999*s)) :
    u ≤ 0.544*v := by
  unfold cone at *
  linarith only [hs,(abs_le.mp h1).2,(abs_le.mp h2).1,mul_le_mul_of_nonneg_right hd hs]

theorem large_jump {d r x u v : ℝ} (hd : 0 < d) (hu : d ≤ 0.0402)
    (hr : 0 < r) (hx : 0.998*r ≤ x) (hb : |u-x| ≤ cone d*x)
    (hl : u ≤ v) (h : 1.125*d*((u+v)/2) < v-u) : 1.076*d*r ≤ v-u := by
  have hx' : 0 ≤ x := by linarith
  have h0 : 1.076*r ≤ 1.125*((u+v)/2) := by
    unfold cone at *
    linarith only [hr,hx,(abs_le.mp hb).1,hl,mul_le_mul_of_nonneg_right hu hx']
  linarith only [h,mul_le_mul_of_nonneg_left h0 hd.le]
end Wits.Gaussian.Remote
