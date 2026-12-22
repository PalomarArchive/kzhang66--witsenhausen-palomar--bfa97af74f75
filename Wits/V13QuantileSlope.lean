/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13LawGain
public import Wits.GainWork

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
open Sharp Central
def slope (p : Parameters) := p.σ*Real.sqrt (2*Real.pi)
def debit (p : Parameters) (ξ θ : ℝ) :=
  ∫ u in θ..ξ, quant p u-quant p θ
variable (p : Parameters)

theorem slope_positive : 0 < slope p := by have := p.hs;unfold slope;positivity

theorem quant_deriv {t : ℝ} (ht : t ∈ unitI) :
    HasDerivAt (quant p) ((dens p (quant p t))⁻¹) t ∧
    slope p ≤ (dens p (quant p t))⁻¹ := by
  refine ⟨by simpa only [rank_quant p ht] using quant_D p (quant p t),?_⟩
  have h : 0 < dens p (quant p t) := gaussianPDFReal_pos _ _ _ p.Vpos
  have hc := (le_abs_self _).trans (Gain.density_cap p (quant p t))
  have hm := one_div_le_one_div_of_le h hc
  rw [one_div,one_div,maxDensity,inv_inv,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq p.hs.le,mul_comm] at hm
  exact hm

theorem quant_growth {u v : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI) (h : u ≤ v) :
    slope p*(v-u) ≤ quant p v-quant p u := by
  let f (t : ℝ) := quant p t - slope p*t
  have hd (t : ℝ) (ht : t ∈ unitI) :
      HasDerivAt f ((dens p (quant p t))⁻¹-slope p) t := by
    simpa only [mul_one] using (quant_deriv p ht).1.fun_sub ((hasDerivAt_id' t).const_mul (slope p))
  have hm : MonotoneOn f unitI := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (quant_deriv p (interior_subset hx)).2
  have he := hm hu hv h
  unfold f at he
  linarith

theorem quant_int : Integrable (quant p) Sharp.U := by
  have hi : Integrable (fun x : ℝ => x) p.source := by
    apply (p.source_moment.1.add (integrable_const (1:ℝ))).mono' measurable_id.aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.add_apply,Real.norm_eq_abs,id_eq]
    nlinarith [sq_abs x,sq_nonneg (|x|-1)]
  exact (transfer_U hi).1

theorem linear_int (a b θ : ℝ) :
    (∫ u in a..b, slope p*(u-θ)) =
    slope p/2*((b-θ)^2-(a-θ)^2) := by
  have hd (x : ℝ) : HasDerivAt (fun u => slope p/2*(u-θ)^2) (slope p*(x-θ)) x := by
    convert (((hasDerivAt_id' x).sub_const θ).pow 2).const_mul (slope p/2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem debit_lower {ξ θ : ℝ} (hx : ξ ∈ Icc (0:ℝ) 1) (ht : θ ∈ unitI) :
    slope p/2*(ξ-θ)^2 ≤ debit p ξ θ := by
  unfold debit
  have he := linear_int p θ ξ θ
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at he
  rw [← he]
  have hi : IntegrableOn (fun u => quant p u-quant p θ) unitI :=
    (quant_int p).sub (integrable_const _)
  have hc : IntegrableOn (fun u => slope p*(u-θ)) (Icc 0 1) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  rcases le_total θ ξ with h|h
  · have sub : Ioo θ ξ ⊆ unitI := Ioo_subset_Ioo ht.1.le hx.2
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on (hc.mono_set (sub.trans Ioo_subset_Icc_self)) (hi.mono_set sub)
      measurableSet_Ioo (fun u hu => quant_growth p ht (sub hu) hu.1.le)
  have sub : Ioo ξ θ ⊆ unitI := Ioo_subset_Ioo hx.1 ht.2.le
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm ξ θ,neg_le_neg_iff,
    intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on (hi.mono_set sub) (hc.mono_set (sub.trans Ioo_subset_Icc_self))
    measurableSet_Ioo (fun u hu => by linarith only [quant_growth p (sub hu) ht hu.2.le])
end Refit

end Wits.Gaussian.V13
