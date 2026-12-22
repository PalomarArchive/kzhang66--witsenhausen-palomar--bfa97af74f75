/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinBound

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
section
variable (H : Branch p a b) {M : Mesh a b n}
theorem pin_meas (hp : H.pinned E M P) : Measurable P := by
  classical
  have he : P = (Icc a b).piecewise (M.line P) H.T := by
    ext y
    by_cases hy : y ∈ Icc a b
    · simp [hy,M.line_eq hp.2.1 hy]
    simp [hy,hp.1 _ hy]
  rw [he]
  exact (M.line_cont _).measurable.piecewise measurableSet_Icc H.meas

theorem pin_moment (hp : H.pinned E M P) : Integrable (fun x => P x ^2) p.source := by
  apply (integrableOn_univ.mp)
  rw [← union_compl_self (Icc a b)]
  apply IntegrableOn.union (((M.continuous hp.2.1).fun_pow 2).integrableOn_compact isCompact_Icc)
  apply H.moment.integrableOn.congr_fun _ measurableSet_Icc.compl
  intro x hx
  simp only [hp.1 x hx]


theorem pin_adm (hp : H.pinned E M P) : Admissible p.source P (p.fit H.T) :=
  H.admissible (H.pin_meas hp) (H.pin_moment hp)

theorem pin_cost (hp : H.pinned E M P) :
    Integrable (H.priceRow P) ∧
    (∫ x in Icc a b, H.priceRow P x) = p.cost P (p.fit H.T) - p.cost H.T (p.fit H.T) := by
  have ha := H.pin_adm hp
  have hi := row_int ha (p.k^2)
  have ht := row_int H.adm (p.k^2)
  obtain ⟨hj,he⟩ := Gain.to_density (p := p) (hi.sub ht)
  refine ⟨hj,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [priceRow,hp.1 x hx]),
    cost,J_row ha,J_row H.adm,← integral_sub hi ht]
  exact he

end
theorem pin_bounds (he : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.pinned E (M n) (U n)) :
    ∃ B ≥ 1, ∀ᶠ n in atTop, H.Bounds B (L n) (U n) := by
  obtain ⟨C,hC,hc⟩ := pin_uniform he hl hg hp
  obtain ⟨T,hT,ht⟩ := cont_bound H.cont
  obtain ⟨D,hD,hd⟩ := cont_bound H.dc
  obtain ⟨Q,hQ,hq⟩ := cont_bound H.qc
  obtain ⟨J,hJ,hj⟩ := H.jet_bound
  obtain ⟨R,hR,_,hr⟩ := H.post_bound
  let B := 1+C+T+D+Q+J+R
  have hb : 1 ≤ B := by unfold B;linarith
  refine ⟨B,hb,?_⟩
  filter_upwards [hc] with n hh
  have hn := (M n).hn
  have h1 : 1 ≤ (L n:ℝ) := by exact_mod_cast hn
  refine ⟨hb,hn,fun x hx => (ht _ hx).trans (by unfold B;linarith),?_,
    fun x hx => (hh _ hx).trans (div_le_div_of_nonneg_right (by unfold B;linarith) (sq_nonneg _)),
    fun x hx => (hd _ hx).trans (by unfold B;linarith),fun x hx => (hq _ hx).trans (by unfold B;linarith),
    fun x hx => (hj _ hx).trans (by unfold B;linarith),fun y => (hr y).trans (by unfold B;linarith)⟩
  intro x hx
  have hh' := (hh x hx).trans (div_le_self hC.le (one_le_pow₀ h1))
  unfold B
  linarith [abs_sub_le (U n x) (H.T x) 0,ht x hx,show |U n x-0| = |U n x| by simp,
    show |H.T x-0| = |H.T x| by simp]

theorem pin_cost_estimate {M : Mesh a b n} (hp : H.pinned E M P)
    (hb : H.Bounds B n P) {C : ℝ} (hc : 0 < C)
    (hc' : ∀ u ∈ Icc (-B) B, |deriv (deriv (deriv (R (p.fit H.T)))) u| ≤ C) :
    |p.cost P (p.fit H.T)-p.cost H.T (p.fit H.T)-H.normErr P| ≤
      (p.maxDensity*C*B^3*volume.real (Icc a b))/(n:ℝ)^6 := by
  have hi := (H.wc.fun_mul ((H.cont.fun_sub (M.continuous hp.2.1)).fun_pow 2)).integrableOn_compact
    (μ := volume) isCompact_Icc
  obtain ⟨hj,he⟩ := H.pin_cost hp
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

theorem pin_sixth (he : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.pinned E (M n) (U n)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |p.cost (U n) (p.fit H.T)-p.cost H.T (p.fit H.T)-H.normErr (U n)| ≤ C/(L n:ℝ)^6 := by
  obtain ⟨B,_,hb⟩ := pin_bounds he hl hg hp
  have hc : ContinuousOn (deriv (deriv (deriv (R (p.fit H.T))))) (Icc (-B) B) :=
    fun u _ => (H.analytic u).deriv.deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨C,hC,hh⟩ := cont_bound hc
  exact ⟨_,hb.mono (fun n hn => pin_cost_estimate (hp n) hn hC hh)⟩

end Branch
end Wits.Gaussian.Spline
