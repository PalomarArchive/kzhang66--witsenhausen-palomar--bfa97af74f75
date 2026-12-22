/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14StrongRow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
abbrev ChoiceBox := (Bits × ℝ) × ℝ × ℝ × ℝ
def supportsCut (p : Parameters) (A : ℝ) (z : ChoiceBox) : Prop :=
  Opt (p.k^2) (R (p.d z.1.1)) z.2.1 z.2.2.1 →
  A*min ((z.2.2.2-z.2.2.1)^2) (z.1.2^2) ≤
    dens p z.2.1 * p.gap z.1.1 z.2.1 z.2.2.2

theorem near_cut (hx : x ∈ clear (p.T r))
    (hA : A < p.k^2*dens p x/deriv (p.T r) x) (h0 : 0 ≤ A) :
    ∀ᶠ z in 𝓝 ((r,(0:ℝ)),x,p.T r x,p.T r x), supportsCut p A z := by
  have h1 : A < dens p x * p.k^2 * Fine.jac p r (p.T r x) := by
    have he := inverse_jac (p := p) hx.1.differentiableAt
    rw [← mul_lt_mul_iff_of_pos_right hx.2,mul_assoc (dens p x * p.k^2),he,mul_one,
      mul_comm (dens p x)]
    exact (lt_div_iff₀ hx.2).mp hA
  let f := fun z : ChoiceBox × ℝ =>
    z.1.2.2.1 + z.2*(z.1.2.2.2 - z.1.2.2.1)
  have hj : ∀ᶠ z : ChoiceBox in 𝓝 ((r,(0:ℝ)),x,p.T r x,p.T r x),
      ∀ t ∈ Icc (0:ℝ) 1, A ≤ dens p z.2.1 * p.k^2 * Fine.jac p z.1.1 (f (z,t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hq : Continuous (fun z : ChoiceBox × ℝ => Fine.jac p z.1.1.1 (f z)) :=
      (jac_cont p).comp (show Continuous (fun z : ChoiceBox × ℝ => (z.1.1.1,f z)) by unfold f;fun_prop)
    have hd : Continuous (fun z : ChoiceBox × ℝ => dens p z.1.2.1) :=
      (d_cont p).comp continuous_fst.snd.fst
    have hs := (hd.mul (continuous_const (y := p.k^2))).mul hq
    have he := (hs.tendsto (((r,(0:ℝ)),x,p.T r x,p.T r x),t)).eventually_const_lt
      (by simpa [f] using h1 : A < _)
    exact he.mono (fun _ h => h.le)
  filter_upwards [hj] with z hz
  intro h
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) h0).trans
    (displaced_row p _ _ _ _ _ h hz)

end Wits.Gaussian.V14
