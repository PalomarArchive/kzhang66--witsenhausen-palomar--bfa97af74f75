/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Adapting
public import Wits.V11Moving
public import Wits.V11CompactBranch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 1900
set_option maxHeartbeats 600000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
open V11
variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}

theorem regular_point (ht : p.T r ∈ p.canonical) (hx : x ∈ clear (p.T r)) :
    V11.regular (p.k^2) (R (p.d r)) (p.T r) x := by
  refine ⟨fun _ ho => Fine.continuous_unique ht hx.1.continuousAt ho,?_⟩
  change deriv (Fine.state p r) (p.T r x) ≠ 0
  rw [(Fine.state_D p r _).deriv]
  intro h
  have he := Fine.inverse_jac (p := p) hx.1.differentiableAt
  rw [h, zero_mul] at he
  exact zero_ne_one he

theorem rows_along_codes (D : Bits → ℝ → ℝ) {K B : ℝ}
    (hj : Continuous (fun z : Bits × ℝ => D z.1 z.2))
    (hd : ∀ s, Continuous (D s))
    (hg : ∀ s y, |D s y| ≤ 2*|y|+B)
    (hk : 0 < K) (hb : 0 ≤ B) (hq : Tendsto q atTop (𝓝 r)) :
    V11.Rows K (fun n => R (D (q n))) (R (D r)) := by
  have hlim (y : ℝ) : Tendsto (fun n => D (q n) y) atTop (𝓝 (D r y)) := by
    have h1 := hj.tendsto (r,y)
    have h2 := hq.prodMk_nhds (tendsto_const_nhds (x := y))
    exact h1.comp h2
  exact moving_rows (d := fun n => D (q n)) (h := D r) hk
    (fun n => hd (q n)) (hd r) hb (fun n => hg (q n)) (hg r) hlim

theorem d_continuous (p : Parameters) (s : Bits) : Continuous (p.d s) :=
  trial_cont p.σ (profile s)

theorem d_growth (p : Parameters) (s : Bits) (y : ℝ) :
    |p.d s y| ≤ 2*|y|+2*(p.σ+1) :=
  trial_bound p.hs (profile s) y

theorem analytic_rows (p : Parameters) (hq : Tendsto q atTop (𝓝 r)) :
    V11.Rows (p.k^2) (fun n => R (p.d (q n))) (R (p.d r)) :=
  rows_along_codes p.d p.d_joint (d_continuous p) (d_growth p) p.Kpos
    (by have hp := p.hs; positivity) hq

theorem branch_uniform (ht : p.T r ∈ p.canonical) (hq : Tendsto q atTop (𝓝 r))
    (hc : IsCompact K) (hk : K ⊆ clear (p.T r)) :
    uniform_two (fun n => p.T (q n)) (p.T r) K :=
  (analytic_rows p hq).uniform (fun n x => p.signal_last (q n) x) (p.signal_last r) hc
    (fun _ hx => regular_point ht (hk hx))

theorem curvature_sign (ht : p.T r ∈ p.canonical) (hq : Tendsto q atTop (𝓝 r))
    (hc : IsCompact K) (hk : K ⊆ clear (p.T r)) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε)
    (hc2 : (∀ x ∈ K, b ≤ deriv (deriv (p.T r)) x) ∨
           (∀ x ∈ K, deriv (deriv (p.T r)) x ≤ -b)) :
    ∀ᶠ n in atTop,
      (∀ x ∈ K, (1-ε)*b ≤ deriv (deriv (p.T (q n))) x) ∨
      (∀ x ∈ K, deriv (deriv (p.T (q n))) x ≤ -((1-ε)*b)) := by
  filter_upwards [branch_uniform ht hq hc hk (ε*b) (mul_pos he hb)] with n hn
  rcases hc2 with h|h
  · left;intro x hx
    linarith only [h x hx, (abs_lt.mp (hn x hx).2.2.2).1]
  · right;intro x hx
    linarith only [h x hx,(abs_lt.mp (hn x hx).2.2.2).2]

end Wits.Gaussian.V14
