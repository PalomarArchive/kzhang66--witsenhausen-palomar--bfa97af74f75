/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoMeter

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}

noncomputable def segment (p : Parameters) (A : ℝ → ℝ) (l r u v : ℝ) :=
  (r-l)*∫ t in (0:ℝ)..1, dens p (l+(r-l)*t) *
    Knots.bill p A (l+(r-l)*t) ((1-t)*u+t*v)

theorem cost_zero (p : Parameters) (A : ℝ → ℝ) (l u v : ℝ) :
    segment p A l l u v = 0 := by simp [segment]

theorem segment_affine (p : Parameters) (A : ℝ → ℝ) (l r d c : ℝ) :
    segment p A l r (d*l+c) (d*r+c) =
      ∫ x in l..r, dens p x * Knots.bill p A x (d*x+c) := by
  by_cases he : r=l
  · subst r
    simp [cost_zero]
  let F := fun x => dens p x * Knots.bill p A x (d*x+c)
  have h (t : ℝ) : (1-t)*(d*l+c)+t*(d*r+c) = d*(l+(r-l)*t)+c := by ring
  simp only [segment,h]
  change (r-l)*(∫ t in (0:ℝ)..1, F (l+(r-l)*t)) = ∫ x in l..r, F x
  rw [intervalIntegral.integral_comp_add_mul _ (sub_ne_zero.mpr he),smul_eq_mul,
    mul_inv_cancel_left₀ (sub_ne_zero.mpr he)]
  simp

theorem segment_expense (p : Parameters) (A : ℝ → ℝ) (d : Formula) (hl : l ≤ r) :
    expense p A (Ioc l r) d = segment p A l r (line d l) (line d r) := by
  rw [line,line,segment_affine,intervalIntegral.integral_of_le hl,expense,
    ←integral_indicator measurableSet_Ioc,source,
    integral_gaussianReal_eq_integral_smul p.Vpos,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc l r <;> simp [hx,dens,line,smul_eq_mul]

end Wits.Gaussian.V13.Design.Mesh
