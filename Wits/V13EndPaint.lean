/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndTail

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

variable {X : ℕ → ℚ} {R : Route} {D : ℕ → ℕ → Formula}

noncomputable def paint (X : ℕ → ℚ) (D : ℕ → ℕ → Formula) : Route → ℝ → ℝ
  | [] => fun _ => 0
  | (i,j)::r => fun x => if x ∈ Ioc (X i:ℝ) (X j:ℝ) then line (D i j) x else paint X D r x

theorem paint_signal (p : Parameters) (X : ℕ → ℚ) (D : ℕ → ℕ → Formula) (R : Route) :
    Signal p (paint X D R) := by
  induction R with
  | nil => exact const_ok p 0
  | cons pair R ih =>
    obtain ⟨i,j⟩ := pair
    have h₁ := line_ok p (D i j)
    let s := Ioc (X i:ℝ) (X j:ℝ)
    have hs : MeasurableSet s := measurableSet_Ioc
    refine ⟨h₁.1.ite hs ih.1,?_⟩
    apply ((h₁.2.indicator hs).add (ih.2.indicator hs.compl)).congr
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp [paint,show x ∈ Ioc (X i:ℝ) (X j:ℝ) from hx,hx]
    simp [paint,show x ∉ Ioc (X i:ℝ) (X j:ℝ) from hx,hx]

def rationalPaint (X : ℕ → ℚ) (D : ℕ → ℕ → Formula) : Route → ℚ → ℚ
  | [] => fun _ => 0
  | (i,j)::r => fun x => if X i < x ∧ x ≤ X j then (D i j).1*x+(D i j).2
                        else rationalPaint X D r x

theorem rationalPaint_cast (X : ℕ → ℚ) (D : ℕ → ℕ → Formula) (R : Route) (w : ℚ) :
    (rationalPaint X D R w:ℝ) = paint X D R w := by
  induction R with
  | nil => simp [rationalPaint,paint]
  | cons pair R ih =>
    obtain ⟨i,j⟩ := pair
    by_cases he : X i < w ∧ w ≤ X j <;> simp [rationalPaint,paint,line,ih,he]

theorem outside_zero (hx : Monotone X) (hr : Chain s j R)
    (h : x ∉ Ioc (X 0:ℝ) (X j:ℝ)) : paint X D R x = 0 := by
  induction hr with
  | start => rfl
  | @add s i j R _ hij ih =>
    have h₀ := Rat.cast_le (K := ℝ) |>.mpr (hx (Nat.zero_le i))
    have h₁ := Rat.cast_le (K := ℝ) |>.mpr (hx hij)
    have hh : x ∉ Ioc (X i:ℝ) (X j:ℝ) := fun ht => h ⟨h₀.trans_lt ht.1,ht.2⟩
    simp only [paint,if_neg hh]
    exact ih (fun ht => h ⟨ht.1,ht.2.trans h₁⟩)

noncomputable def charge (p : Parameters) (A : ℝ → ℝ) (X : ℕ → ℚ)
    (D : ℕ → ℕ → Formula) (i j : ℕ) :=
  expense p A (Ioc (X i:ℝ) (X j:ℝ)) (D i j)

theorem route_bill (ha : Signal p A) (hx : Monotone X) (hr : Chain s j R)
    (D : ℕ → ℕ → Formula) :
    (∫ x in Ioc (X 0:ℝ) (X j:ℝ), Knots.bill p A x (paint X D R x) ∂p.source)
      = total (charge p A X D) R := by
  induction hr with
  | start => simp [total]
  | @add s i j R _ hij ih =>
    have hi : Integrable (fun x => Knots.bill p A x (paint X D ((i,j)::R) x)) p.source :=
      row_int (fitted_cross (paint_signal p X D ((i,j)::R)) ha) (p.k^2)
    have h₀ := Rat.cast_le (K := ℝ) |>.mpr (hx (Nat.zero_le i))
    have h₁ := Rat.cast_le (K := ℝ) |>.mpr (hx hij)
    rw [←Ioc_union_Ioc_eq_Ioc h₀ h₁, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn,total_step,add_comm,←ih]
    congr 1
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x ex
      simp only [paint,if_pos (show x ∈ Ioc (X i:ℝ) (X j:ℝ) from ex)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x ex
    simp only [paint,if_neg (show x ∉ Ioc (X i:ℝ) (X j:ℝ) from fun e => not_lt.mpr ex.2 e.1)]

end Wits.Gaussian.V13.Design.Mesh
