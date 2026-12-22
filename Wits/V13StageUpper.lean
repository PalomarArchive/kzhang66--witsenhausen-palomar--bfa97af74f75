/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13StageBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide TableBound Transfer Stage Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
def omega (p : Parameters) := width (root p) 0
def term (p : Parameters) := Fin.M p (omega p)
def bill (p : Parameters) := p.optimum/p.k^2-term p

theorem diverges (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    Tendsto (fun n => root (P n)) atTop atTop ∧
    ∀ᶠ n in atTop, (root (P n))^2 = log (1/(P n).k) := by
  have ht : Tendsto (fun n => (P n).k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk,.of_forall fun n => (P n).hk⟩
  have hl : Tendsto (fun n => log (1/(P n).k)) atTop atTop := by
    simpa only [one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)
  refine ⟨tendsto_atTop.2 ?_,?_⟩
  · intro c
    filter_upwards [hl.eventually (eventually_ge_atTop (c^2))] with n hn
    exact (le_abs_self c).trans (by rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt hn)
  filter_upwards [hl.eventually (eventually_ge_atTop 0)] with n hn
  exact Real.sq_sqrt hn

theorem formula (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, let D := log (1/(P n).k); 0 < omega (P n) ∧ (omega (P n))^2 =
                      16*D+4*log D+8*log (3*√(2*Real.pi)) := by
  obtain ⟨hl,he⟩ := diverges hk
  filter_upwards [he,hl.eventually (wide_enough 0)] with n hn hw
  obtain ⟨_,_,_,hp,hs⟩ := hw
  dsimp only
  refine ⟨hp,?_⟩
  rw [omega,hs,span,coef,← hn,Real.log_pow]
  push_cast
  ring

theorem price (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    upperAt (fun n => riskCap (omega (P n))/(P n).k^2) (2/3) := by
  intro r hr
  obtain ⟨hl,he⟩ := diverges hk
  have hh := ((principal_limit 0).add remote_zero).comp hl
  simp only [neg_zero,Real.exp_zero,mul_one,add_zero,Function.comp_def] at hh
  filter_upwards [he,hl.eventually (wide_enough 0),
    hl.eventually (eventually_ge_atTop 1), hh.eventually (gt_mem_nhds hr)] with n hn hw ha ht
  obtain ⟨_,hb,hb',_⟩ := hw
  have hd := remote_bound ha hb hb'
  rw [Wide.scale (P n).hk hn] at hd ht
  rw [omega,riskCap,add_div]
  exact lt_of_le_of_lt (add_le_add le_rfl hd) ht

theorem upper_C2 (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    upperAt (fun n => bill (P n)) (2/3) := by
  intro r hr
  filter_upwards [formula hk,price hk r hr] with n hn ht
  have hh := div_le_div_of_nonneg_right (centered_upper (P n) hn.1) (P n).Kpos.le
  rw [add_div,mul_div_cancel_left₀ _ (P n).Kpos.ne'] at hh
  unfold bill term
  linarith only [hh,ht]
end Wits.Gaussian.V13.Expansion
