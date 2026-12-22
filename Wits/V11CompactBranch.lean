/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Tracking

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D Bn : ℕ → ℝ → ℝ}

def uniform_two (Bn : ℕ → ℝ → ℝ) (T : ℝ → ℝ) (I : Set ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ I,
    AnalyticAt ℝ (Bn n) x ∧ |Bn n x-T x| < ε ∧ |deriv (Bn n) x-deriv T x| < ε ∧
    |deriv (deriv (Bn n)) x-deriv (deriv T) x| < ε

theorem close_along {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |u n-v n| < ε := by
  have ht := (hu.sub hv).abs
  rw [sub_self,abs_zero] at ht
  exact ht.eventually_lt_const hε

theorem Rows.uniform (s : Rows K D Q) (hb : ∀ n x, Last K (D n) x (Bn n x))
    (ht : ∀ z, Last K Q z (T z)) (hc : IsCompact I)
    (hr : ∀ x ∈ I, regular K Q T x) : uniform_two Bn T I := by
  intro ε hε
  by_contra hn
  obtain ⟨k,hk,h⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  have he (i : ℕ) : ∃ x ∈ I, ¬ (AnalyticAt ℝ (Bn (k i)) x ∧ |Bn (k i) x-T x| < ε ∧
      |deriv (Bn (k i)) x-deriv T x| < ε ∧
      |deriv (deriv (Bn (k i))) x-deriv (deriv T) x| < ε) := by
    by_contra! hf
    exact h i hf
  choose u hu hu' using he
  obtain ⟨x,hx,φ,hφ,hl⟩ := hc.tendsto_subseq hu
  have h0 := hk.comp hφ.tendsto_atTop
  obtain ⟨ha,hb',_⟩ := s.at_regular hb ht (hr _ hx) h0 hl
  obtain ⟨h1,h2,h3⟩ := s.branch_limit hb ht (hr _ hx) h0 hl
  have h4 := close_along h1 (ha.continuousAt.tendsto.comp hl) hε
  have h5 := close_along h2 (ha.deriv.continuousAt.tendsto.comp hl) hε
  have h6 := close_along h3 (ha.deriv.deriv.continuousAt.tendsto.comp hl) hε
  obtain ⟨n,h',h4',h5',h6'⟩ := (hb'.and (h4.and (h5.and h6))).exists
  exact hu' (φ n) ⟨h'.2,h4',h5',h6'⟩

theorem Rows.on_branches (s : Rows K D Q) (hb : ∀ n x, Last K (D n) x (Bn n x))
    (ht : ∀ z, Last K Q z (T z)) (hc : IsCompact I)
    (ha : ∀ x ∈ I, AnalyticAt ℝ T x) (hu : ∀ x ∈ I, ∀ v, Opt K Q x v → v = T x) :
    uniform_two Bn T I := by
  exact s.uniform hb ht hc fun x hx => ⟨hu x hx,
    (inv_first (analytic_state K s.final)
      (fun y => inverse_state s.pos s.final (ht y).1) (ha _ hx)).1⟩

end Wits.Gaussian.V11
