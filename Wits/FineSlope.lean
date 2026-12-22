/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpTheorem
public import Wits.ResolutionAsymptote

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}

def state (p : Parameters) (s : Bits) := inverseState (p.k^2) (R (p.d s))
def jac (p : Parameters) (s : Bits) (v : ℝ) := 1+(2*p.k^2)⁻¹*deriv (deriv (R (p.d s))) v

theorem state_D (p : Parameters) (s : Bits) (v : ℝ) :
    HasDerivAt (state p s) (jac p s v) v :=
  (hasDerivAt_id' v).add (((p.decoded_smooth s).2.1 v).hasDerivAt.const_mul _)

theorem state_cont (p : Parameters) :
    Continuous (fun y : Bits × ℝ => state p y.1 y.2) :=
  continuous_snd.add (continuous_const.mul p.risk_jets.1)

theorem jac_cont (p : Parameters) :
    Continuous (fun y : Bits × ℝ => jac p y.1 y.2) :=
  continuous_const.add (continuous_const.mul p.risk_jets.2)

theorem state_at (p : Parameters) (s : Bits) {x v : ℝ}
    (hv : Opt (p.k^2) (R (p.d s)) x v) :
    state p s v = x := by
  have he := stationary hv ((p.decoded_smooth s).1 v).hasDerivAt
  have hk := p.Kpos
  have h2 : deriv (R (p.d s)) v = -(p.k^2*(2*(v-x))) := by linarith
  unfold state inverseState
  have hk0 := p.hk
  rw [h2]
  field_simp
  ring

theorem state_T (p : Parameters) (s : Bits) (x : ℝ) : state p s (p.T s x) = x :=
  state_at p s (p.signal_last s x).1

theorem inverse_jac (hx : DifferentiableAt ℝ (p.T r) x) :
    jac p r (p.T r x)*deriv (p.T r) x = 1 := by
  have he := (state_D p r (p.T r x)).comp x hx.hasDerivAt
  rw [show state p r ∘ p.T r = id from funext (state_T p r)] at he
  exact he.unique (hasDerivAt_id x)

theorem row_D (p : Parameters) (s : Bits) (x v : ℝ) :
    HasDerivAt (row (p.k^2) (R (p.d s)) x) (2*p.k^2*(state p s v-x)) v := by
  have hk := p.Kpos
  convert ((((hasDerivAt_id' v).sub_const x).pow 2).const_mul (p.k^2)).add
    ((p.decoded_smooth s).1 v).hasDerivAt using 1
  · rfl
  have hk0 := p.hk
  unfold state inverseState
  field_simp
  ring

theorem continuous_unique (ht : p.T r ∈ p.canonical) (hx : ContinuousAt (p.T r) x)
    (hv : Opt (p.k^2) (R (p.d r)) x v) : v = p.T r x := by
  have h := (least_trace p.Kpos (p.decoded_smooth r).1.continuous
    (fun x => (p.signal_last r x).1) x).2 v hv
  have he := Remote.contact_at_continuity ht (EventuallyEq.rfl : p.T r =ᵐ[p.source] p.T r) hx
  exact le_antisymm ((p.signal_last r x).2 v hv) (he.le.trans h)

end Wits.Gaussian.Fine
