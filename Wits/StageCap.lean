/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageAsymptote

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)

def Dval (p : Parameters) := log (1/p.k)
def wideSource (P : ℕ → Parameters) :=
  Tendsto (fun n => (P n).k) atTop (𝓝 0) ∧
  Tendsto (fun n => (P n).σ/((root (P n))^3)) atTop atTop

structure Scale (P : ℕ → Parameters) (A : ℕ → ℝ) : Prop where
  large : Tendsto A atTop atTop
  eq : ∀ᶠ n in atTop, A n ^ 2 = log (1/(P n).k)
  fast : Tendsto (fun n => (P n).σ/(A n)^3) atTop atTop

theorem fast_scale (hp : wideSource P) : Scale P (fun n => root (P n)) := by
  have hk : Tendsto (fun n => (P n).k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp.1,.of_forall fun n => (P n).hk⟩
  have hl : Tendsto (fun n => log (1/(P n).k)) atTop atTop := by
    simpa only [one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hk)
  refine ⟨tendsto_atTop.2 ?_,?_,hp.2⟩
  · intro c
    filter_upwards [hl.eventually (eventually_ge_atTop (c^2))] with n hn
    exact (le_abs_self c).trans (by rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt hn)
  filter_upwards [hl.eventually (eventually_ge_atTop 0)] with n hn
  exact Real.sq_sqrt hn

def residualCost (p : Parameters) := p.optimum/p.k^2-baseline p
theorem upper_stage (hg : Scale P A) :
    upperAt (fun n => residualCost (P n)) (2/3) := by
  intro r hr
  have hh := ((principal_limit 0).add remote_zero).comp hg.large
  simp only [neg_zero,Real.exp_zero,mul_one,add_zero,Function.comp_def] at hh
  filter_upwards [hg.eq,hg.large.eventually (wide_enough 0),
    hg.large.eventually (eventually_ge_atTop 1), hh.eventually (gt_mem_nhds hr)] with n he hw ha ht
  obtain ⟨hp,hb,hb',hpos,hs⟩ := hw
  have hk := (P n).Kpos
  have hu := refined_upper (P n).source hpos hk
  have hd := remote_bound ha hb hb'
  change (P n).optimum ≤ _ at hu
  rw [hs] at hu
  rw [residualCost,baseline_eq he]
  rw [Wide.scale (P n).hk he] at hd ht
  rw [div_le_iff₀ hk] at hd
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hk] at ht
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hk]
  linarith

end Wits.Gaussian.Stage
