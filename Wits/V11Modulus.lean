/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11RowPrice
public import Wits.ObserveOptimize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def rate (p : Parameters) (x : ℝ) : ℝ :=
  (Field.coeff p+2*Field.scale p)*Real.sqrt x + Field.coeff p*x

def psi (p : Parameters) (x : ℝ) :=
  Real.sqrt (8*(Field.coeff p+2*Field.scale p)*Real.sqrt x + (8*Field.coeff p+4)*x)

theorem psi_square (p : Parameters) {x : ℝ} (hx : 0 ≤ x) :
    psi p x ^ 2 = 8*rate p x+4*x := by
  have := Field.coeff_pos p
  have := Field.scale_nn p
  unfold psi rate
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem optimize_row {m e u v : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hu : 0 < u) (hv : 0 ≤ v)
    (ht : ∀ t : ℝ, 0 < t → t ≤ 1 → t*m ≤ u*e+2*v*t^2) :
    m ≤ (u+2*v)*Real.sqrt e + u*e := by
  rcases he.eq_or_lt with h|h
  · subst e
    have hz := Observe.optimize (M := m) (C := u+2*v) (b := 1) (e := 0)
      (by positivity) one_pos hm le_rfl zero_le_one
      (fun t hp hq => by linarith [ht t hp hq,mul_nonneg hu.le (sq_nonneg t)])
    rw [Real.sqrt_zero]
    nlinarith
  rcases le_total 1 e with h1|h1
  · have hs := Real.one_le_sqrt.mpr h1
    linarith [ht 1 one_pos le_rfl,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ u+2*v by positivity)]
  have hs := Real.sqrt_pos.mpr h
  have hb := ht _ hs (by simpa using Real.sqrt_le_sqrt h1)
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hu.le he))
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm,← sq,Real.sq_sqrt he]
  rw [Real.sq_sqrt he] at hb
  linarith

theorem eq_rowact (hc : Field.Control p h B) (ha : Admissible p.source A h)
    (he : 0 ≤ x) (hl : p.cost A h - p.cost B h ≤ x) :
    p.mse A h B h ≤ rate p x := by
  have hm : 0 ≤ p.mse A h B h :=
    integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply optimize_row hm he (Field.coeff_pos p) (Field.scale_nn p)
  intro t ht ht'
  exact (Field.fixed_price ha hc ht ht').trans
    (add_le_add (mul_le_mul_of_nonneg_left hl (Field.coeff_pos p).le) le_rfl)

theorem cross_distance (hc : Field.Control p h B) (ha : Admissible p.source A h)
    (ht : Admissible p.source T h) (lb : a ≤ p.optimum)
    (hla : p.cost A h - a ≤ x) (hlt : p.cost T h - a ≤ y) :
    p.act A (p.fit A) T h ≤ Real.sqrt x + psi p x + psi p y := by
  have hb : a ≤ p.cost B h := lb.trans (cost_lower p.Kpos hc.adm)
  have hof : a ≤ p.cost A (p.fit A) :=
    lb.trans (cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha))
  have ho : a ≤ p.cost A h := lb.trans (cost_lower p.Kpos ha)
  have ho' : a ≤ p.cost T h := lb.trans (cost_lower p.Kpos ht)
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have h1 := eq_rowact hc ha hx (by linarith)
  have h2 := eq_rowact hc ht hy (by linarith)
  have h3 : p.mse A h A (p.fit A) ≤ x := by
    rw [Observe.mse_fit ha]
    linarith
  have hf : Admissible p.source A (p.fit A) := fitted_admissible p.source_moment.1 ha
  have h4 := p.mse_via hf ht ha
  rw [Observe.mse_symmetric p A (p.fit A) A h, Observe.mse_symmetric p T h A h] at h4
  have h5 := p.mse_via ha ht hc.adm
  have hw : 0 ≤ rate p x := by unfold rate;have := Field.coeff_pos p;have := Field.scale_nn p;positivity
  have hw' : 0 ≤ rate p y := by unfold rate;have := Field.coeff_pos p;have := Field.scale_nn p;positivity
  have hp : 0 ≤ psi p x := Real.sqrt_nonneg _
  have hq : 0 ≤ psi p y := Real.sqrt_nonneg _
  apply (p.act_le hf ht).trans
  apply le_trans _ (add_le_add (le_add_of_nonneg_left (Real.sqrt_nonneg x)) le_rfl)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨add_nonneg hp hq,by linarith [mul_nonneg hp hq,psi_square p hx,psi_square p hy]⟩

end Wits.Gaussian.V11
