/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveSum
public import Wits.V11Response

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V11.Field
open Parameters Transfer Stability
open Observe (budget budget_pos prior prior_budget decay decay_nn shell_density zone_mass bill err)
set_option maxHeartbeats 2300000
variable {p : Parameters} {S T h d : ℝ → ℝ}

def radius (p : Parameters) := budget p+(2+budget p)/p.k
theorem radpos (p : Parameters) : 0 < radius p := by
  have := budget_pos p
  have := p.hk
  unfold radius
  positivity

structure Control (p : Parameters) (h T : ℝ → ℝ) : Prop where
  adm : Admissible p.source T h
  opt : ∀ x, Opt (p.k^2) (R h) x (T x)
  cap : ∀ x, row (p.k^2) (R h) x (T x) ≤ p.k^2*(x^2+(2*radius p)^2)
  sig : ∀ x, |T x| ≤ 2*|x|+2*radius p
  recv : ∀ y, |h y| ≤ 2*|y|+2*radius p
  cont : Continuous h
  lip : ∀ {y z m : ℝ}, |y| ≤ m → |z| ≤ m → |h y-h z| ≤ (m+2*radius p)^2*|y-z|

theorem response_control {A : ℝ → ℝ} (ha : Signal p A)
    (hb : prior (p.source.map A) (budget p))
    (had : Admissible p.source T (p.fit A))
    (ht : ∀ x, Last (p.k^2) (R (p.fit A)) x (T x)) :
    Control p (p.fit A) T := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff ha.1.aemeasurable).mpr inferInstance
  have hk := p.hk
  have hm := budget_pos p
  have hr : budget p ≤ radius p := le_add_of_nonneg_right (by positivity)
  have hr' : (2+budget p)/p.k ≤ radius p := le_add_of_nonneg_left hm.le
  have hg (y : ℝ) : |p.fit A y| ≤ 2*|y|+budget p :=
    (post_growth hb.1 y).trans (add_le_add le_rfl hb.2)
  have h0 := R_zero hm.le hg
  have h1 : 2+budget p ≤ 2*radius p*p.k := by
    linarith [(div_le_iff₀ hk).mp hr',mul_pos (radpos p) hk]
  have hc (x : ℝ) : row (p.k^2) (R (p.fit A)) x (T x) ≤ p.k^2*(x^2+(2*radius p)^2) := by
    apply ((ht x).1 0).trans
    unfold row
    linarith only [h0,pow_le_pow_left₀ (by positivity : 0 ≤ 2+budget p) h1 2]
  refine ⟨had, fun x => (ht x).1, hc,fun x => growth p.Kpos (R_nn _ _)
    (by have := radpos p;positivity) (hc x),fun y => (hg y).trans (by linarith),
    post_cont _,?_⟩
  intro y z m hy hz
  refine Cutoff.mv (fun v => (posterior_variance (p.source.map A) v).differentiableAt.hasDerivAt)
    ?_ hy hz
  intro t hv
  obtain ⟨h2,h3⟩ := derivative_bound hb.1 t
  rw [abs_of_nonneg h2]
  exact h3.trans (pow_le_pow_left₀ (by positivity) (by linarith [hb.2]) _)

def toll (p : Parameters) (h T : ℝ → ℝ) (x u : ℝ) :=
  row (p.k^2) (R (h)) x u-row (p.k^2) (R (h)) x (T x)
def H (p : Parameters) := 8+8*(radius p)

theorem H_min (p : Parameters) : 8 ≤ H p := by unfold H;linarith [(radpos p)]
theorem toll_nn (ht : Control p h T) (x u : ℝ) : 0 ≤ toll p h T x u :=
  sub_nonneg.mpr (ht.opt x u)
theorem toll_total (ha : Admissible p.source S (h)) (ht : Control p h T) :
    Integrable (fun x => toll p h T x (S x)) p.source ∧
    (∫ x, toll p h T x (S x) ∂p.source) = (p.cost S h-p.cost T h) := by
  have h1 := row_int ha (p.k^2)
  have h2 := row_int ht.adm (p.k^2)
  refine ⟨h1.sub h2,?_⟩
  unfold toll
  rw [integral_sub h1 h2,←J_row ha,←J_row ht.adm]
  rfl

theorem bill_total (ha : Admissible p.source S (h)) (ht : Control p h T) :
    Integrable (fun x => bill (h) (S x) (T x)) p.source ∧
    (∫ x, bill (h) (S x) (T x) ∂p.source) = p.mse S (h) T (h) := by
  have hi := p.loss2_int ha ht.adm
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

theorem far_penalty (ht : Control p h T) {x u : ℝ}
    (hu : H p*(1+|x|) < |u|) :
    p.k^2*u^2/4 + R (h) u ≤ toll p h T x u ∧
      row (p.k^2) (R (h)) x (T x) ≤ p.k^2*u^2/4 := by
  have h0 := ht.cap x
  have he : 8*|x|+8*(radius p) < |u| := by
    unfold H at hu;linarith [mul_nonneg (radpos p).le (abs_nonneg x)]
  have h1 : 64*x^2 ≤ u^2 := by
    have hi := pow_le_pow_left₀ (by positivity : 0 ≤ 8*|x|) (by linarith [(radpos p)] : 8*|x| ≤ |u|) 2
    rw [mul_pow,sq_abs,sq_abs] at hi;linarith
  have h2 : 64*(radius p)^2 ≤ u^2 := by
    have hi := pow_le_pow_left₀ (by have := (radpos p);positivity : 0 ≤ 8*(radius p))
      (by linarith [abs_nonneg x] : 8*(radius p) ≤ |u|) 2
    rw [sq_abs] at hi;linarith
  have h3 : row (p.k^2) (R (h)) x (T x) ≤ p.k^2*u^2/8 := by
    apply h0.trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ p.Kpos.le
    linarith [sq_nonneg u]
  constructor
  · have h4 : u^2/2 ≤ (u-x)^2 := by linarith [sq_nonneg (u-4*x),sq_nonneg u,h1]
    unfold toll
    unfold row at *
    linarith only [mul_le_mul_of_nonneg_left h4 p.Kpos.le,h3,mul_nonneg p.Kpos.le (sq_nonneg u)]
  linarith [mul_nonneg p.Kpos.le (sq_nonneg u)]

end Wits.Gaussian.V11.Field
