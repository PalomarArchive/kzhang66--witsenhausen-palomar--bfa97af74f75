/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineWeight

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}

abbrev Site := (Bits × ℝ) × ℝ
abbrev Pt := Site × ℝ
def weightCut (p : Parameters) (r : Bits) (α t x : ℝ) :=
  p.k^2*t^2*(α*mass p (p.T r) x)
def extra (p : Parameters) (s : Bits) (t v B x : ℝ) :=
  p.k^2*B^3*Resolution.cap (t/B) (state p s v) x
def dominatedAt (p : Parameters) (r : Bits) (α B : ℝ) (y : Site) (x : ℝ) :=
  weightCut p r α y.1.2 x ≤ dens p x * p.gap y.1.1 x y.2 + extra p y.1.1 y.1.2 y.2 B x

theorem extra_nn (p : Parameters) (s : Bits) (t v x : ℝ) (hb : 0 < b) :
    0 ≤ extra p s t v b x := mul_nonneg (by positivity) (le_max_left _ _)

theorem row_cont (p : Parameters) :
    Continuous (fun q : Bits × ℝ × ℝ => row (p.k^2) (R (p.d q.1)) q.2.1 q.2.2) := by
  have hc : Continuous (Function.uncurry (fun s => R (p.d s))) :=
    p.risk_joint.comp ((profile_cont.comp continuous_fst).prodMk continuous_snd)
  exact (continuous_const.mul ((continuous_snd.snd.sub continuous_snd.fst).pow 2)).add
    (hc.comp (continuous_fst.prodMk continuous_snd.snd))

theorem site_bound (p : Parameters) (s : Bits) (x v u : ℝ) :
    row (p.k^2) (R (p.d s)) x v - row (p.k^2) (R (p.d s)) x u ≤ p.gap s x v :=
  sub_le_sub_left ((p.signal_last s x).1 u) _

theorem cut_local (p : Parameters) (r : Bits) (α v : ℝ) (hx : x ∈ clear (p.T r)) :
    Tendsto (fun z : Pt => weightCut p r α z.1.1.2 z.2)
      (𝓝 (((r,(0:ℝ)),v),x)) (𝓝 0) := by
  have hc : ContinuousAt (fun z : Pt => mass p (p.T r) z.2) (((r,(0:ℝ)),v),x) := by
    exact (show ContinuousAt (mass p (p.T r)) (((((r,(0:ℝ)),v),x) : Pt).2) from mass_cont p hx).tendsto.comp
      (continuous_snd.tendsto _)
  have hh : ContinuousAt (fun z : Pt => weightCut p r α z.1.1.2 z.2) (((r,(0:ℝ)),v),x) :=
    (continuousAt_const.mul (continuous_fst.fst.snd.continuousAt.pow 2)).mul
      (continuousAt_const.mul hc)
  simpa only [weightCut,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using hh.tendsto

theorem away_local {α : ℝ} (hx : x ∈ clear (p.T r)) (hb : 0 < b)
    (hv : v ≠ p.T r x) (ht : p.T r ∈ p.canonical) :
    ∀ᶠ z : Pt in 𝓝 (((r,(0:ℝ)),v),x), dominatedAt p r α b z.1 z.2 := by
  let u := p.T r x
  let f := fun y : Pt => dens p y.2 * (row (p.k^2) (R (p.d y.1.1.1)) y.2 y.1.2 -
    row (p.k^2) (R (p.d y.1.1.1)) y.2 u)
  have h1 := (row_cont p).comp (show Continuous (fun z : Pt => (z.1.1.1,z.2,z.1.2)) by fun_prop)
  have h2 := (row_cont p).comp (show Continuous (fun z : Pt => (z.1.1.1,z.2,u)) by fun_prop)
  have hf : Continuous f := ((d_cont p).comp continuous_snd).mul (h1.sub h2)
  have h0 : 0 < f (((r,(0:ℝ)),v),x) := by
    apply mul_pos (d_pos ..)
    apply sub_pos.mpr
    exact lt_of_not_ge fun he => hv (continuous_unique ht hx.1.continuousAt
      (fun w => he.trans ((p.signal_last r x).1 w)))
  filter_upwards [(cut_local p r α v hx).eventually_lt (hf.tendsto _) h0] with z hz
  exact hz.le.trans (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (site_bound p z.1.1.1 z.2 z.1.2 u) (d_pos ..).le)
      (extra_nn _ _ _ _ _ hb))

end Wits.Gaussian.Fine
