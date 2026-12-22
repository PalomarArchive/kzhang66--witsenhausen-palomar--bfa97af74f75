/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinFifth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem pin_project_limit (he : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.pinned E (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*H.normErr (U n)) atTop (𝓝 (∫ x in Icc a b, H.coeff x)) := by
  choose Q hq using fun n => (H.projection_unique (M n)).exists
  obtain ⟨C,_,hc⟩ := pin_fifth he hl hg hq hp
  have h0 := (tendsto_natCast_atTop_atTop.comp hl).const_div_atTop C
  apply (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have hq' := (tendsto_iff_dist_tendsto_zero.mp (projected_limit hl hg hq))
  have hh := h0.add hq'
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [hc] with n hn
  apply le_trans (dist_triangle _ ((L n:ℝ)^4*H.normErr (Q n)) _)
  apply add_le_add _ le_rfl
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  apply (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ (L n:ℝ)^4)).trans_eq
  have := (M n).hn
  simp only [Function.comp_apply]
  field_simp
  try ring

theorem pin_old_limit (he : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.pinned E (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*(p.cost (U n) (p.fit H.T)-p.cost H.T (p.fit H.T))) atTop
      (𝓝 (∫ x in Icc a b, H.coeff x)) := by
  obtain ⟨C,hc⟩ := pin_sixth he hl hg hp
  have h0 := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp hl)).const_div_atTop C
  apply (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have he := (tendsto_iff_dist_tendsto_zero.mp (pin_project_limit he hl hg hp))
  have hh := h0.add he
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [hc] with n hn
  apply le_trans (dist_triangle _ ((L n:ℝ)^4*H.normErr (U n)) _)
  apply add_le_add _ le_rfl
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  apply (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (L n:ℝ)^4)).trans_eq
  have := (M n).hn
  simp only [Function.comp_apply]
  field_simp
end Branch


end Wits.Gaussian.Spline
