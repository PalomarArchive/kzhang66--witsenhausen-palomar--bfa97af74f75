/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveBounds
public import Wits.CurveRow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem cost_estimate {M : Mesh a b n} (hp : H.projects M P)
    (hb : H.Bounds B n P) {C : ℝ} (hc : 0 < C)
    (hc' : ∀ u ∈ Icc (-B) B, |deriv (deriv (deriv (R (p.fit H.T)))) u| ≤ C) :
    |p.cost P (p.fit H.T)-p.cost H.T (p.fit H.T)-H.normErr P| ≤
      (p.maxDensity*C*B^3*volume.real (Icc a b))/(n:ℝ)^6 := by
  have hi := (H.wc.fun_mul ((H.cont.fun_sub (M.continuous hp.2.1)).fun_pow 2)).integrableOn_compact
    (μ := volume) isCompact_Icc
  obtain ⟨hj,he⟩ := H.row_cost hp
  have hh : ‖∫ x in Icc a b, H.priceRow P x - H.w x*(H.T x-P x)^2‖ ≤
      p.maxDensity*(C*(B/(n:ℝ)^2)^3)*volume.real (Icc a b) := by
    apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    intro x hx
    rw [Real.norm_eq_abs,priceRow,w,
      show dens p x * (row (p.k^2) (R (p.fit H.T)) x (P x) - row (p.k^2) (R (p.fit H.T)) x (H.T x)) - p.k^2*dens p x/H.d x*(H.T x-P x)^2 =
        dens p x * ((row (p.k^2) (R (p.fit H.T)) x (P x) - row (p.k^2) (R (p.fit H.T)) x (H.T x))
        - (p.k^2/H.d x)*(H.T x-P x)^2) by ring,abs_mul]
    have hr := (H.row_rem hc.le hc' hx (hb.orig x hx) (hb.proj x hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb.err x hx) 3) hc.le)
    exact mul_le_mul (Gain.density_cap p x) hr (abs_nonneg _) p.maxDensity_nn
  rw [integral_sub hj.integrableOn hi,Real.norm_eq_abs,he] at hh
  apply hh.trans_eq
  rw [div_pow,← pow_mul,show (2*3:ℕ) = 6 by decide]
  ring

theorem sixth_order (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |p.cost (U n) (p.fit H.T)-p.cost H.T (p.fit H.T)-H.normErr (U n)| ≤ C/(L n:ℝ)^6 := by
  obtain ⟨B,_,hb⟩ := bounds hl hg hp
  have hc : ContinuousOn (deriv (deriv (deriv (R (p.fit H.T))))) (Icc (-B) B) :=
    fun u _ => (H.analytic u).deriv.deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨C,hC,hh⟩ := cont_bound hc
  exact ⟨_,hb.mono (fun n hn => cost_estimate (hp n) hn hC hh)⟩

theorem old_limit (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*(p.cost (U n) (p.fit H.T)-p.cost H.T (p.fit H.T))) atTop
      (𝓝 (∫ x in Icc a b, H.coeff x)) := by
  obtain ⟨C,hc⟩ := sixth_order hl hg hp
  have h0 := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp hl)).const_div_atTop C
  apply (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have he := (tendsto_iff_dist_tendsto_zero.mp (projected_limit hl hg hp))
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
