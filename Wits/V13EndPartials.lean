/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndEnvelope

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

noncomputable def xSlope (p : Parameters) (A : ℝ → ℝ) (x u : ℝ) :=
  deriv (dens p) x * Knots.bill p A x u - dens p x * (2*p.k^2*(u-x))

noncomputable def uSlope (p : Parameters) (A : ℝ → ℝ) (x u : ℝ) :=
  dens p x * (2*p.k^2*(u-x)+deriv (R (p.fit A)) u)

theorem state_partial (p : Parameters) (A : ℝ → ℝ) (x u : ℝ) :
    HasDerivAt (fun t => fee p A t u) (xSlope p A x u) x := by
  have hd := (Expansion.density_diff p x).differentiableAt.hasDerivAt
  have hg := ((((hasDerivAt_id' x).const_sub u).pow 2).const_mul (p.k^2)).add_const (R (p.fit A) u)
  unfold fee xSlope Knots.bill row
  convert hd.mul hg using 1
  try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  ring

theorem action_partial (hM : 0 ≤ M) (hc : Continuous (p.fit A))
    (hg : ∀ y, |p.fit A y| ≤ 2*|y|+M) (x u : ℝ) :
    HasDerivAt (fun t => fee p A x t) (uSlope p A x u) u := by
  have hd := (risk_differentiable hM hc hg u).hasDerivAt
  have he := ((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (p.k^2)).add hd
  unfold fee uSlope Knots.bill row
  convert he.const_mul (dens p x) using 1
  ring

theorem blend_deriv (x y z : ℝ) :
    HasDerivAt (fun t => mix t y z) (1-z) x ∧ HasDerivAt (fun t => mix x t z) z y := by
  simp_rw [mix_alt]
  constructor
  · simpa using ((hasDerivAt_id' x).const_mul (1-z)).add_const (z*y)
  simpa using ((hasDerivAt_id' y).const_mul z).const_add ((1-z)*x)

theorem four_partials (hM : 0 ≤ M) (hc : Continuous (p.fit A))
    (hg : ∀ y, |p.fit A y| ≤ 2*|y|+M) (x y u v z : ℝ) :
    let X := mix x y z
    let U := mix u v z
    let f := fee p A
    let d := xSlope p A X U
    let e := uSlope p A X U
    HasDerivAt (fun t => f (mix t y z) U) (d*(1-z)) x ∧
    HasDerivAt (fun t => f (mix x t z) U) (d*z) y ∧
    HasDerivAt (fun t => f X (mix t v z)) (e*(1-z)) u ∧
    HasDerivAt (fun t => f X (mix u t z)) (e*z) v := by
  intro X U f d e
  have hs := state_partial p A X U
  have hu := action_partial hM hc hg X U
  have h₁ := hs.comp (h := fun t => mix t y z) x (blend_deriv x y z).1
  have h₂ := hs.comp (h := fun t => mix x t z) y (blend_deriv x y z).2
  have h₃ := hu.comp (h := fun t => mix t v z) u (blend_deriv u v z).1
  have h₄ := hu.comp (h := fun t => mix u t z) v (blend_deriv u v z).2
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem effort (p : Parameters) (hx : |x| ≤ r) (hu : |u| ≤ y) :
    p.k^2*(u-x)^2 ≤ p.k^2*(y+r)^2 ∧ |2*p.k^2*(u-x)| ≤ 2*p.k^2*(y+r) := by
  have h := (abs_sub u x).trans (add_le_add hu hx)
  constructor
  · rw [←sq_abs (u-x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) p.Kpos.le
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*p.k^2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Wits.Gaussian.V13.Design.Mesh
