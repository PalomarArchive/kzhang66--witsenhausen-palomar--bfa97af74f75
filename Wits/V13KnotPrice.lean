/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotClip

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

theorem price_nn (hm : mean p s m) (r : ℝ) : 0 ≤ price p s m r := by
  rw [price,sub_nonneg]
  rcases le_total m r with hh|hh
  · rw [max_eq_right (by linarith),mul_zero]
    exact integral_nonneg fun _ => le_max_right _ _
  rw [max_eq_left (by linarith),←mean_sub hm]
  exact integral_mono ((id_int p).sub (integrable_const r)).integrableOn
    (right_int p r).integrableOn (fun _ => le_max_left _ _)

theorem off_cell (_hs : MeasurableSet s) (hc : OrdConnected s) (hm : mean p s m)
    (hr : r ∉ s) : price p s m r = 0 := by
  apply le_antisymm _ (price_nn hm r)
  by_cases hh : ∀ x ∈ s, x ≤ r
  · have hz : (∫ x in s, max (x-r) 0 ∂p.source) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact max_eq_right (sub_nonpos.mpr (hh x hx))
    rw [price,hz]
    exact sub_nonpos.mpr (mul_nonneg measureReal_nonneg (le_max_right _ _))
  push_neg at hh
  obtain ⟨x,hx,ht⟩ := hh
  have hz : (∫ y in s, max (r-y) 0 ∂p.source) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    apply max_eq_right
    exact sub_nonpos.mpr (le_of_not_ge fun he => hr (hc.out hy hx ⟨he,ht.le⟩))
  rw [flip_price hm,hz]
  exact sub_nonpos.mpr (mul_nonneg measureReal_nonneg (le_max_right _ _))

theorem cell_bound (hs : MeasurableSet s) (hc : OrdConnected s) (hm : mean p s m)
    (hd : (aux p).source.real s ≤ ρ) (r : ℝ) :
    price p s m r ≤ basic p*decay p r*ρ^2/2 := by
  have hb := basic_pos p
  have ht := decay_pos p r
  by_cases hr : r ∈ s
  · refine le_trans ?_ ((hinge_weight p hs hc hr).trans (by gcongr))
    by_cases h0 : 0 ≤ r
    · simp only [price,hinge,if_pos h0]
      exact sub_le_self _ (mul_nonneg measureReal_nonneg (le_max_right _ _))
    rw [flip_price hm]
    simp only [hinge,if_neg h0]
    exact sub_le_self _ (mul_nonneg measureReal_nonneg (le_max_right _ _))
  rw [off_cell hs hc hm hr]
  positivity

theorem price_cont (p : Parameters) (s : Set ℝ) (m : ℝ) :
    Continuous (price p s m) := by
  have hh : Continuous (fun r => ∫ x in s, max (x-r) 0 ∂p.source) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    rw [←integral_sub (right_int p x).integrableOn (right_int p y).integrableOn]
    apply le_trans abs_integral_le_integral_abs
    have he : (∫ _t in s, |x-y| ∂p.source) ≤ |x-y| := by
      rw [setIntegral_const,smul_eq_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one
    apply le_trans _ he
    apply integral_mono ((right_int p x).integrableOn.sub (right_int p y).integrableOn).abs (integrable_const _)
    intro t
    dsimp only [Pi.sub_apply]
    exact abs_le.mpr ⟨by
      simp only [max_def]; split_ifs <;> linarith [neg_le_abs (x-y),le_abs_self (x-y)], by
      simp only [max_def];split_ifs <;> linarith [neg_le_abs (x-y),le_abs_self (x-y)]⟩
  unfold price
  exact hh.sub (continuous_const.mul ((continuous_const.sub continuous_id').max continuous_const))
end Knots

end Wits.Gaussian.V13
