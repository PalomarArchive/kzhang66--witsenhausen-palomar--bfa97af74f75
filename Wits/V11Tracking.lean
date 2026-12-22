/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11RootChart

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D Bn : ℕ → ℝ → ℝ} {k : ℕ → ℕ} {u : ℕ → ℝ}

def regular (K : ℝ) (Q T : ℝ → ℝ) (x : ℝ) :=
  (∀ w, Opt K Q x w → w = T x) ∧ deriv (inverseState K Q) (T x) ≠ 0

theorem Rows.at_regular (s : Rows K D Q) (hb : ∀ n x, Last K (D n) x (Bn n x))
    (ht : ∀ z, Last K Q z (T z)) (hr : regular K Q T x)
    (hk : Tendsto k atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    AnalyticAt ℝ T x ∧
    (∀ᶠ n in atTop, regular K (D (k n)) (Bn (k n)) (u n) ∧
      AnalyticAt ℝ (Bn (k n)) (u n)) ∧
    Tendsto (fun n => Bn (k n) (u n)) atTop (𝓝 (T x)) := by
  have h := hk.prodMk hu
  refine ⟨regular_choice s.pos s.final ht hr.1 hr.2,?_,?_⟩
  · obtain ⟨e,he,_,hchart⟩ := s.chart hr.2 zero_lt_one
    have hconf := s.confine (I := Ioo (T x-e) (T x+e)) isOpen_Ioo
      (fun v hv => by rw [hr.1 v hv];exact ⟨by linarith,by linarith⟩)
    filter_upwards [hk.eventually hchart,h.eventually hconf] with n hn hy
    have hv := (hb (k n) (u n)).1
    have hw := hy _ hv
    have hd := hn.1 _ hw
    have hun : ∀ v, Opt K (D (k n)) (u n) v → v = Bn (k n) (u n) :=
      fun v h' => hn.2 _ _ _ (hy v h') hw h' hv
    exact ⟨⟨hun,hd⟩,regular_choice s.pos (s.analytic _) (hb _) hun hd⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hconf := s.confine (I := Metric.ball (T x) ε) Metric.isOpen_ball
      (fun v hv => by rw [hr.1 v hv];exact Metric.mem_ball_self hε)
    exact (h.eventually hconf).mono fun n hn => hn _ (hb _ _).1

theorem Rows.branch_limit (s : Rows K D Q) (hb : ∀ n x, Last K (D n) x (Bn n x))
    (ht : ∀ z, Last K Q z (T z)) (hr : regular K Q T x)
    (hk : Tendsto k atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => Bn (k n) (u n)) atTop (𝓝 (T x)) ∧
    Tendsto (fun n => deriv (Bn (k n)) (u n)) atTop (𝓝 (deriv T x)) ∧
    Tendsto (fun n => deriv (deriv (Bn (k n))) (u n)) atTop (𝓝 (deriv (deriv T) x)) := by
  obtain ⟨hT,ha,h1⟩ := s.at_regular hb ht hr hk hu
  have hf := s.first_state hk h1
  have hg := s.second_state hk h1
  have hi (n y) := inverse_state s.pos (s.analytic n) (hb n y).1
  have hj (y) := inverse_state s.pos s.final (ht y).1
  have h2 : Tendsto (fun n => deriv (Bn (k n)) (u n)) atTop (𝓝 (deriv T x)) := by
    rw [(inv_first (analytic_state K s.final) hj hT).2]
    apply (hf.inv₀ hr.2).congr'
    filter_upwards [ha] with n hn
    exact (inv_first (analytic_state K (s.analytic _)) (hi _) hn.2).2.symm
  refine ⟨h1,h2,?_⟩
  rw [inv_second (analytic_state K s.final) hj hT]
  apply ((hg.mul h2).neg.div (hf.pow 2) (pow_ne_zero _ hr.2)).congr'
  filter_upwards [ha] with n hn
  exact (inv_second (analytic_state K (s.analytic _)) (hi _) hn.2).symm

end Wits.Gaussian.V11
