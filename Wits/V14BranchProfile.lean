/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PinRising
public import Wits.V14KnotLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline Central
open Function
variable {p : Parameters} {a b l t v x y q ε c : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {M : Mesh a b n} {H : Branch p a b}

open Fine
def intensity (p : Parameters) (T : ℝ → ℝ) (x : ℝ) :=
  p.k^2*dens p x * (deriv (deriv T) x)^2 / deriv T x

theorem intensity_cont (p : Parameters) (hk : Icc a b ⊆ clear T) :
    ContinuousOn (intensity p T) (Icc a b) := by
  have hc : Continuous (dens p) := by unfold dens gaussianPDFReal; fun_prop
  have h1 : ContinuousOn (deriv T) (Icc a b) :=
    fun _ hx => (hk hx).1.deriv.continuousAt.continuousWithinAt
  have h2 : ContinuousOn (deriv (deriv T)) (Icc a b) :=
    fun _ hx => (hk hx).1.deriv.deriv.continuousAt.continuousWithinAt
  exact ((continuousOn_const.mul hc.continuousOn).mul (h2.pow 2)).div h1 fun _ hx =>
    (hk hx).2.ne'

theorem intensity_nn (p : Parameters) (hx : x ∈ clear T) :
    0 ≤ intensity p T x :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Stage.dens_nn p _)) (sq_nonneg _))
    hx.2.le

def active (p : Parameters) (T : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in Ioc a b, V13.Design.Mesh.weight p T x

theorem active_nn (ht : T ∈ p.canonical) (a b : ℝ) :
    0 ≤ active p T a b :=
  integral_nonneg_of_ae (ae_restrict_of_ae ((clear_ae ht).mono fun _ hx =>
    (weight_regular p hx).1))

theorem branch_from_clear (ht : T ∈ p.canonical) (hab : a < b) (hk : Icc a b ⊆ clear T)
    {ρ : ℝ → ℝ} (hc : ContinuousOn ρ (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < ρ x) (hi : (∫ x in Icc a b, ρ x) = 1) :
    ∃ H : Branch p a b, H.T = T ∧ H.ρ = ρ ∧ H.d = deriv T ∧ H.q = deriv (deriv T) := by
  have h := V13.Tail.self_best ht
  refine ⟨⟨T,deriv T,deriv (deriv T),deriv (deriv (deriv T)),ρ,hab,h.input.1,h.input.2,
    fun _ hx => (hk hx).1.differentiableAt.hasDerivAt.hasDerivWithinAt,
    fun _ hx => (hk hx).1.deriv.differentiableAt.hasDerivAt.hasDerivWithinAt,
    fun _ hx => (hk hx).1.deriv.deriv.differentiableAt.hasDerivAt.hasDerivWithinAt,
    fun _ hx => (hk hx).1.deriv.deriv.deriv.continuousAt.continuousWithinAt,
    fun _ hx => (hk hx).2,?_,hp,hc,hi⟩,rfl,rfl,rfl,rfl⟩
  intro x _
  have hs := Wits.stationary (h.opt x)
    (V13.Inverse.smooth h (T x)).differentiableAt.hasDerivAt
  linarith only [hs]

end Wits.Gaussian.V14
