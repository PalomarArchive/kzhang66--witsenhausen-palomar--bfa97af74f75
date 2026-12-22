/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideLeading

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}

def root (p : Parameters) := √(Real.log (1/p.k))
def broad (P : ℕ → Parameters) := Tendsto (fun n => (P n).k) atTop (𝓝 0) ∧
  Tendsto (fun n => (P n).σ/root (P n)) atTop atTop

theorem log_grows (hp : broad P) : Tendsto (fun n => Real.log (1/(P n).k)) atTop atTop := by
  have hk : Tendsto (fun n => (P n).k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp.1,.of_forall fun n => (P n).hk⟩
  simpa only [one_div,Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hk)

theorem regime (hp : broad P) : Regime P (fun n => root (P n)) := by
  refine ⟨tendsto_atTop.2 ?_,?_,hp.2⟩
  · intro c
    filter_upwards [(log_grows hp).eventually (eventually_ge_atTop (c^2))] with n hn
    exact (le_abs_self c).trans (by rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt hn)
  filter_upwards [(log_grows hp).eventually (eventually_ge_atTop 0)] with n hn
  exact scale (P n).hk (Real.sq_sqrt hn)

theorem optimal_cap (hp : Regime P A) :
    upperAt (fun n => (P n).optimum/((P n).k^2*A n^2)) (4/3) := by
  intro r hr
  filter_upwards [hp.parameter,hp.large.eventually (eventually_gt_atTop 0),
    (ceiling_limit.comp hp.large).eventually (gt_mem_nhds hr)] with n hn ha hh
  have he := upper (P n).source ha
  rw [hn] at he
  exact he.trans_lt hh

theorem optimal_run (hp : Regime P A)
    (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (ho : ∀ n, (P n).cost (U n) (H n) = (P n).optimum) : Competitive P A U H := by
  refine ⟨hp,ha,?_⟩
  simp_rw [amount,ho]
  exact optimal_cap hp

theorem eq_sharp (hp : broad P)
    (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (ho : ∀ n, (P n).cost (U n) (H n) = (P n).optimum) :
    Tendsto (fun n => (P n).optimum/((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => (∫ x, (U n x-x)^2 ∂(P n).source)/Real.log (1/(P n).k)) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => (∫ q, squareErr (U n) (H n) q ∂(P n).source.prod noise) /
      ((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 0) := by
  obtain ⟨h1,h2,h3⟩ := leading (optimal_run (regime hp) ha ho)
  refine ⟨h1.congr' ?_,h2.congr' ?_,h3.congr' ?_⟩
  all_goals
    filter_upwards [(log_grows hp).eventually (eventually_ge_atTop 0)] with n hn
    simp only [amount,first,second,root,ho,Real.sq_sqrt hn]
end Wits.Gaussian.Wide
