/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffTotals
public import Wits.V13OffTaylor
public import Wits.V13OffSaving
public import Wits.V13OffKnots

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem sixth_order (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |p.cost (U n) (p.fit H.T)-p.cost H.T (p.fit H.T)-H.total (U n)| ≤ C/(L n:ℝ)^6 := by
  obtain ⟨B,_,hb⟩ := bounds hl hg hp
  have hc : ContinuousOn (deriv (deriv (deriv (R (p.fit H.T))))) (Icc (-B) B) :=
    fun u _ => (H.analytic u).deriv.deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨C,hC,hh⟩ := cont_bound hc
  exact ⟨_,hb.mono (fun n hn => cost_estimate (hp n) hn hC hh)⟩

theorem old_limit (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*(p.cost (U n) (p.fit H.T)-p.cost H.T (p.fit H.T))) atTop
      (𝓝 (∫ x in Icc a b, H.offCoeff x)) := by
  obtain ⟨C,hc⟩ := sixth_order hl hg hp
  have h0 := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp hl)).const_div_atTop C
  apply (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have he := (tendsto_iff_dist_tendsto_zero.mp (total_limit hl hg hp))
  have hh := h0.add he
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [hc] with n hn
  apply le_trans (dist_triangle _ ((L n:ℝ)^4*H.total (U n)) _)
  apply add_le_add _ le_rfl
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  apply (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (L n:ℝ)^4)).trans_eq
  have := (M n).hn
  simp only [Function.comp_apply]
  field_simp
theorem refit_limit (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*(reduced p (U n)-reduced p H.T)) atTop
      (𝓝 (∫ x in Icc a b, H.offCoeff x)) := by
  obtain ⟨C,hC,hc⟩ := eighth_order hl hg hp
  have h0 := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp hl)).const_div_atTop C
  have he : Tendsto (fun n => (L n:ℝ)^4*H.rebate (U n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    · filter_upwards [hc] with n hn
      exact mul_nonneg (by positivity) hn.1
    filter_upwards [hc] with n hn
    apply (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ (L n:ℝ)^4)).trans_eq
    have := (M n).hn
    simp only [Function.comp_apply]
    field_simp
  have h := (old_limit hl hg hp).sub he
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold rebate reduced
  ring
theorem scheme (H : Branch p a b) (L : ℕ → ℕ) (hn : ∀ n, 0 < L n) :
    ∃ (M : ∀ n, Mesh a b (L n)) (P : ℕ → ℝ → ℝ), ∀ n,
      H.graded (M n) ∧ H.projects (M n) (P n) := by
  choose M hg using fun n => H.mesh_exists (hn n)
  choose P hp using fun n => (H.projection_unique (M n)).exists
  exact ⟨M,P,fun n => ⟨hg n,hp n⟩⟩

end Branch
end Wits.Gaussian.Spline.Off
