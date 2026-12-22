/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotDensity
public import Wits.V13KnotTriangle

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

open Real (sqrt exp)
theorem inverse_integral (h : Response p A B) (hm : sqrt (∫ x, A x^2 ∂p.source) ≤ M) :
    Integrable (fun v => decay p (state p B v)) ∧
    (∫ v, decay p (state p B v)) ≤ 4*p.σ*sqrt (3*Real.pi/2)+2*cap p M := by
  have hd := cap_pos p ((Real.sqrt_nonneg _).trans hm)
  obtain ⟨hi,he⟩ := outer_int (spread p) hd
  have hw := width_pos p
  have hb (v : ℝ) : decay p (state p B v) ≤ width p*outer (spread p) (cap p M) v := by
    have hu := state_cap h hm v
    rw [spread_eq]
    apply mul_le_mul_of_nonneg_left _ hw.le
    apply outer_le
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact hu
  have hc : Measurable (fun v => decay p (state p B v)) := by
    have := h.state_cont
    unfold decay
    fun_prop
  have hi' : Integrable (fun v => decay p (state p B v)) := by
    apply (hi.const_mul (width p)).mono' hc.aestronglyMeasurable
    exact .of_forall fun v => by rw [Real.norm_eq_abs,abs_of_pos (decay_pos _ _)]; exact hb v
  refine ⟨hi',(integral_mono hi' (hi.const_mul _) hb).trans_eq ?_⟩
  rw [integral_const_mul,he]
  change _ = width p + _
  linarith only [congrArg (fun x => 2*cap p M*x) (peak_eq p)]

theorem density_set (hs : MeasurableSet s) (hi : IntegrableOn F s p.source) :
    IntegrableOn (fun x => dens p x*F x) s ∧
    (∫ x in s, dens p x*F x) = ∫ x in s, F x ∂p.source := by
  have ht := Gain.to_density (hi.integrable_indicator hs)
  have he : (fun x => dens p x*s.indicator F x) = s.indicator (fun x => dens p x*F x) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [he,integral_indicator hs,integral_indicator hs,integrable_indicator_iff hs] at ht
  exact ht

theorem density_mass (p : Parameters) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ x in s, dens p x) = p.source.real s := by
  have h := (density_set hs (integrable_const (μ := p.source) (1:ℝ)).integrableOn).2
  simpa only [mul_one,setIntegral_const,smul_eq_mul] using h

theorem strip (p : Parameters) (hab : a ≤ b) (ht : ∀ y ∈ Ioo a b, |y| ≤ |x|) :
    (b-a)*dens p x ≤ p.source.real (Ioo a b) := by
  rw [←density_mass p _ measurableSet_Ioo]
  have hi : Integrable (dens p) := integrable_gaussianPDFReal _ _
  have hu : IntegrableOn (fun _ => dens p x) (Ioo a b) volume :=
    (integrableOn_const (ne_of_lt measure_Ioo_lt_top))
  have hh := setIntegral_mono_on hu hi.integrableOn measurableSet_Ioo (fun y hy => dens_down p (ht y hy))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le hab] at hh
  exact hh
end Knots

end Wits.Gaussian.V13
