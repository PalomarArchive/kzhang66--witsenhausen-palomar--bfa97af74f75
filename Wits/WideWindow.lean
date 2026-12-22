/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideMarks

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
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem reciprocal (hg : Regime P A) :
    Tendsto (fun n => A n/(P n).σ) atTop (𝓝 0) := by
  simpa only [Pi.inv_def,inv_div] using hg.spread.inv_tendsto_atTop

theorem window_cover (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical)
    (hM : 0 < M) (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 < γ) (hγ' : γ < 4) :
    ∀ᶠ n in atTop, 2*M-opening ε*(A n/(P n).σ) ≤
      2*volume.real (bad (P n) (U n) (A n) M ε) + opening ε*frequency (P n) (U n) (A n) M γ := by
  have hh := (reciprocal hg).const_mul (opening ε)
  rw [mul_zero] at hh
  filter_upwards [hg.parameter,hg.large.eventually (eventually_gt_atTop 0),
    hg.large.eventually (two_ends he he' hγ'), hh.eventually (ge_mem_nhds (by positivity : 0 < 2*M))]
    with n hk ha hv hD
  let p := P n
  let T := U n
  let a := A n
  let D := opening ε*(a/p.σ)
  have hp := p.hs
  have ha' : 0 < a := ha
  have hd : 0 ≤ D := by unfold D opening;positivity
  have hd' : p.σ*D = opening ε*a := by unfold D;field_simp
  apply le_trans (union_bound (marks p T a M γ) (bad_finite p T a M ε) p M hd hD ?_)
  · unfold frequency D p T a
    exact le_of_eq (by ring)
  intro x hx hx' hy'
  have h1 : excess p T a x < ε := lt_of_not_ge (fun h =>
    hx' ⟨⟨hx.1,by linarith [hx.2]⟩,h⟩)
  have h2 : excess p T a (x+D) < ε := lt_of_not_ge (fun h =>
    hy' ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,h⟩)
  obtain ⟨r,hr,hm⟩ := hv p T (hc n) hk x (x+D) (by rw [mul_add,hd']) h1 h2
  have h3 : x < r/p.σ := (lt_div_iff₀ hp).mpr ((mul_comm _ _).trans_lt hr.1)
  have h4 : r/p.σ ≤ x+D := (div_le_iff₀ hp).mpr (hr.2.trans_eq (mul_comm _ _))
  refine ⟨r,(marked_iff (hc n) ha hγ M r).mpr ⟨?_,hm⟩,?_,h3.le⟩
  · have h5 : |r/p.σ| ≤ M := abs_le.mpr ⟨hx.1.trans h3.le,by linarith [hx.2]⟩
    rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp] at h5
  linarith
end Wits.Gaussian.Wide
