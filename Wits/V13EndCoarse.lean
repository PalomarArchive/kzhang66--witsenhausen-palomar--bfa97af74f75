/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndRetained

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

variable {H : ℕ}

theorem flat (p : Parameters) (A : ℝ → ℝ) (u : ℝ) (hl : l ≤ r) :
    segment p A l r u u = ∫ x in Ioc l r, Knots.bill p A x u ∂p.source := by
  have he := segment_affine p A l r 0 u
  simp only [zero_mul,zero_add] at he
  symm
  rw [he,intervalIntegral.integral_of_le hl,←integral_indicator measurableSet_Ioc,source,
    integral_gaussianReal_eq_integral_smul p.Vpos,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc l r <;> simp [hx,dens,smul_eq_mul]

noncomputable def lossBound (p : Parameters) (M d r : ℝ) :=
  2*p.k^2*d * (2*(2*r+Knots.cap p M))

theorem comparison_cell (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M)
    (hl : |l| ≤ r) (hx : |x| ≤ r) (hh : l ≤ x) (hd : x-l ≤ δ) :
    Knots.bill p A x (B l) ≤ Knots.bill p A x (B x) + lossBound p M δ r := by
  have he := (h.best l).1 (B x)
  have hf : B x-B l ≤ 2*(2*r+Knots.cap p M) := by
    linarith only [row_cap h hm l,row_cap h hm x,hl,hx,neg_le_abs (B l),le_abs_self (B x)]
  have hg := Knots.cap_pos p ((Real.sqrt_nonneg _).trans hm)
  have hr := (abs_nonneg _).trans hx
  have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity :
    0 ≤ 2*p.k^2)) (by positivity : 0 ≤ 2*(2*r+Knots.cap p M))
  have hz := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*p.k^2*(x-l) from
    mul_nonneg (by positivity) (sub_nonneg.mpr hh))
  unfold Knots.bill lossBound row
  unfold row at he
  linarith only [he,hz.trans hj]

theorem flat_price (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M)
    (hl : |l| ≤ H) (hr : |r| ≤ H) (hh : l ≤ r) (hd : r-l ≤ δ) :
    segment p A l r (B l) (B l) ≤
      ∫ x in Ioc l r, Knots.bill p A x (B x)+lossBound p M δ H ∂p.source := by
  rw [flat _ _ _ hh]
  have hu : Integrable (fun x => Knots.bill p A x (B x)) p.source :=
    row_int (fitted_cross h.output h.input) _
  refine setIntegral_mono_on (row_int (fitted_cross (const_ok p (B l)) h.input) _).integrableOn
    (hu.add (integrable_const _)).integrableOn measurableSet_Ioc ?_
  intro x hx
  exact comparison_cell h hm hl (abs_le.mpr ⟨(abs_le.mp hl).1.trans hx.1.le,
    hx.2.trans (abs_le.mp hr).2⟩) hx.1.le ((sub_le_sub hx.2 (le_refl l)).trans hd)

end Wits.Gaussian.V13.Design.Mesh
