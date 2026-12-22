/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineLocal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}

theorem cap_point (p : Parameters) (r : Bits) {s : Bits} (hB : 0 < B)
    (h1 : α*mass p (p.T r) x ≤ B) (h2 : B^3 ≤ dens p x*m)
    (h3 : p.k^2*m*(x-state p s v)^2 ≤ p.gap s x v) :
    dominatedAt p r α B ((s,t),v) x := by
  have hc : (t/B)^2-(x-state p s v)^2 ≤ Resolution.cap (t/B) (state p s v) x := le_max_right _ _
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ p.k^2*B^3 by positivity)
  have he : p.k^2*B^3*(t/B)^2 = p.k^2*t^2*B := by field_simp
  dsimp only [dominatedAt,extra,weightCut]
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p.k^2*t^2),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ p.k^2*(x-state p s v)^2),
    mul_le_mul_of_nonneg_left h3 (d_pos p x).le,he,hh]

theorem slope_near (hx : x ∈ clear (p.T r)) (hm : m < deriv (p.T r) x) :
    ∀ᶠ z : Pt in 𝓝 (((r,(0:ℝ)),p.T r x),x), ∀ t ∈ Icc (0:ℝ) 1,
    m*jac p z.1.1.1 (z.1.2+t*(m*(z.2-state p z.1.1.1 z.1.2))) ≤ 1 := by
  have hv : m*jac p r (p.T r x) < 1 := by
    have hi := inverse_jac hx.1.differentiableAt
    have hp : 0 < jac p r (p.T r x) := pos_of_mul_pos_left (by linarith : 0 <
      jac p r (p.T r x)*deriv (p.T r) x) hx.2.le
    nlinarith only [hi,mul_lt_mul_of_pos_right hm hp]
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  let f := fun z : Pt × ℝ => z.1.1.2 + z.2*(m*(z.1.2-state p z.1.1.1.1 z.1.1.2))
  have h1 : Continuous (fun z : Pt × ℝ => state p z.1.1.1.1 z.1.1.2) :=
    (state_cont p).comp (show Continuous (fun z : Pt × ℝ => (z.1.1.1.1,z.1.1.2)) from by fun_prop)
  have h2 : Continuous f := by unfold f;fun_prop
  have h3 := (jac_cont p).comp (show Continuous (fun z : Pt × ℝ => (z.1.1.1.1,f z)) from by fun_prop)
  have h4 := (((continuous_const (y := m)).mul h3).tendsto ((((r,(0:ℝ)),p.T r x),x),t))
  apply Filter.Eventually.mono (h4.eventually_lt_const (u := 1) ?_) (fun _ h => h.le)
  simpa [f,state_T] using hv

theorem center_local (hx : x ∈ clear (p.T r)) (hB : 0 < B)
    (hl : α*mass p (p.T r) x < B) (hu : B < mass p (p.T r) x) :
    ∀ᶠ z : Pt in 𝓝 (((r,(0:ℝ)),p.T r x),x), dominatedAt p r α B z.1 z.2 := by
  have hd := d_pos p x
  have h1 : B^3/dens p x < deriv (p.T r) x := by
    rw [div_lt_iff₀ hd,mul_comm (deriv _ _),← mass_cube p hx]
    exact pow_lt_pow_left₀ hu hB.le (by decide)
  obtain ⟨m,hm,hm'⟩ := exists_between h1
  have h2 : B^3 < dens p x*m := by rw [mul_comm];exact (div_lt_iff₀ hd).mp hm
  have hp : 0 < m := lt_trans (by positivity : 0 < B^3/dens p x) hm
  have hz : Tendsto (@Prod.snd Site ℝ) (𝓝 (((r,(0:ℝ)),p.T r x),x)) (𝓝 x) := continuous_snd.tendsto _
  have h3 := ((mass_cont p hx).tendsto.comp hz).const_mul α
  have h4 := ((d_cont p).tendsto x |>.comp hz).mul_const m
  filter_upwards [slope_near hx hm',h3.eventually_lt_const hl,
    h4.eventually_const_lt h2] with z hj h5 h6
  exact cap_point p r hB h5.le h6.le (quadratic_gap p _ _ _ hp hj)

end Wits.Gaussian.Fine
