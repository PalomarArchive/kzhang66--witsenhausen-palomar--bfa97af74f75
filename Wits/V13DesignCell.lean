/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignTrunc

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

theorem Regular.truncated_cell (S : Regular ℓ f g h) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hh : (∀ z ∈ span ℓ, q ≤ h z) ∨ (∀ z ∈ span ℓ, h z ≤ -q))
    (hu : ∀ z ∈ span ℓ, |f z-f 0| ≤ γ/8) (hs : q^2*ℓ^4 ≤ γ^2) (u v : ℝ) :
    q^2*ℓ^5/720 ≤ ∫ z in (-ℓ/2)..(ℓ/2), trunc f γ u v z := by
  by_cases hw : ∃ z ∈ span ℓ, γ ≤ |f z-(u+v*z)|
  · obtain ⟨a,b,ht,hab,hb⟩ := (active_quarter S.pos hγ hu hw).2
    have hp : a ≤ b := by linarith [S.pos]
    have hc : ContinuousOn (trunc f γ u v) (span ℓ) :=
      (continuous_fst.min continuous_snd).comp_continuousOn
        (((S.fc.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).pow 2).prodMk
          continuousOn_const)
    have hi := hc.integrableOn_compact (μ := volume) isCompact_Icc
    have he : (∫ x in Icc a b, γ^2/16) ≤ (∫ z in span ℓ, trunc f γ u v z) :=
      (setIntegral_mono_on (continuous_const.integrableOn_Icc) (hi.mono_set ht)
        measurableSet_Icc hb).trans
        (setIntegral_mono_set hi (.of_forall fun _ => le_min (sq_nonneg _) (sq_nonneg _))
          (.of_forall ht))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hp,hab] at he
    rw [intervalIntegral.integral_of_le S.order,←integral_Icc_eq_integral_Ioc]
    apply le_trans _ he
    linarith only [mul_le_mul_of_nonneg_right hs S.pos.le,
      mul_nonneg (sq_nonneg γ) S.pos.le]
  push_neg at hw
  apply (S.active_free hq hh u v).trans_eq
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le S.order]
  intro z hz
  have he := pow_le_pow_left₀ (abs_nonneg _) (hw z hz).le 2
  rw [sq_abs] at he
  exact (min_eq_left he).symm
end Design

end Wits.Gaussian.V13
