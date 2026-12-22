/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14NearCut

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}

theorem strict_row (ht : p.T r ∈ p.canonical) (hx : x ∈ clear (p.T r)) (hne : v ≠ p.T r x) :
    row (p.k^2) (R (p.d r)) x (p.T r x) < row (p.k^2) (R (p.d r)) x v := by
  exact lt_of_not_ge fun he => hne (continuous_unique ht hx.1.continuousAt
    (fun w => he.trans ((p.signal_last r x).1 w)))

theorem away_cut (ht : p.T r ∈ p.canonical) (hx : x ∈ clear (p.T r)) (hne : v ≠ p.T r x)
    (h0 : 0 ≤ A) (u : ℝ) :
    ∀ᶠ z in 𝓝 ((r,(0:ℝ)),x,u,v), supportsCut p A z := by
  let c := p.T r x
  let g := fun z : ChoiceBox =>
    dens p z.2.1 * (row (p.k^2) (R (p.d z.1.1)) z.2.1 z.2.2.2 -
      row (p.k^2) (R (p.d z.1.1)) z.2.1 c)
  have hg : Continuous g := by
    have h1 := (Fine.row_cont p).comp
      (show Continuous (fun z : ChoiceBox => (z.1.1,z.2.1,z.2.2.2)) by fun_prop)
    have h2 := (Fine.row_cont p).comp
      (show Continuous (fun z : ChoiceBox => (z.1.1,z.2.1,c)) by fun_prop)
    exact ((d_cont p).comp continuous_snd.fst).mul (h1.sub h2)
  have hf : Continuous (fun z : ChoiceBox => A*z.1.2^2) := by fun_prop
  have hp : A*(0:ℝ)^2 < g ((r,0),x,u,v) := by
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_pos (d_pos ..) (sub_pos.mpr (strict_row ht hx hne))
  filter_upwards [(hf.tendsto _).eventually_lt (hg.tendsto _) hp] with z hz
  intro _
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h0).trans
    (hz.le.trans (mul_le_mul_of_nonneg_left (site_bound p _ _ _ c) (d_pos ..).le))

theorem impossible_cut (ht : p.T r ∈ p.canonical) (hx : x ∈ clear (p.T r))
    (hne : u ≠ p.T r x) (A v : ℝ) :
    ∀ᶠ z in 𝓝 ((r,(0:ℝ)),x,u,v), supportsCut p A z := by
  let c := p.T r x
  have h1 := (Fine.row_cont p).comp
    (show Continuous (fun z : ChoiceBox => (z.1.1,z.2.1,c)) by fun_prop)
  have h2 := (Fine.row_cont p).comp
    (show Continuous (fun z : ChoiceBox => (z.1.1,z.2.1,z.2.2.1)) by fun_prop)
  let q : ChoiceBox := ((r,0),x,u,v)
  filter_upwards [(h1.tendsto q).eventually_lt (h2.tendsto q) (strict_row ht hx hne)] with z hz
  intro h
  exact ((not_le.mpr hz) (h c)).elim

theorem point_cut (ht : p.T r ∈ p.canonical) (hx : x ∈ clear (p.T r))
    (hA : A < p.k^2*dens p x/deriv (p.T r) x) (h0 : 0 ≤ A) (u v : ℝ) :
    ∀ᶠ z in 𝓝 ((r,(0:ℝ)),x,u,v), supportsCut p A z := by
  by_cases hu : u = p.T r x
  · by_cases hv : v = p.T r x
    · subst u v
      exact near_cut hx hA h0
    exact away_cut ht hx hv h0 u
  exact impossible_cut ht hx hu A v

end Wits.Gaussian.V14
