/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndPaint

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
variable {e : ℚ} {F : Offers} {b k : ℕ}

def layout (a : Plant) (q : ℕ) (X : ℕ → ℚ) (F : Offers) (e : ℚ) (b : ℕ) :=
  fun i j =>
    let l := winner a q X F e b i j
    chord (X i) (X j) (F i j l).1 (F i j l).2

theorem by_edge (h : Matches a p) (q : ℕ) (hx : Monotone X) (hij : i ≤ j) :
    charge p ((output h).U q) X (layout a q X F e b) i j = paid h q X F e b i j := by
  rw [charge,segment_expense _ _ _ (Rat.cast_le.mpr (hx hij)),paid,trueCost]
  simp only [layout]
  rcases (hx hij).eq_or_lt with hh|hh
  · simp [hh,cost_zero]
  rw [(endpoints hh _ _).1,(endpoints hh _ _).2]

theorem by_route (h : Matches a p) (q : ℕ) (hx : Monotone X) (hr : Chain s j R) :
    total (charge p ((output h).U q) X (layout a q X F e b)) R =
    total (paid h q X F e b) R := by
  induction hr with
  | start => simp [total]
  | add _ hij ih => rw [total_step,total_step,by_edge h q hx hij,ih]

theorem tick_start (k r : ℕ) : (tick k r 0:ℝ) = -(r:ℝ) := by simp [tick]

theorem tick_stop (k r : ℕ) : (tick k r (last k r):ℝ) = (r:ℝ) := by
  unfold last tick
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]
  ring

theorem exterior_ae (p : Parameters) (m : ℕ) :
    (Ioc (-(outer m:ℝ)) (outer m:ℝ))ᶜ =ᵐ[p.source] exterior m := by
  filter_upwards [Ioc_ae_eq_Icc (μ := p.source) (a := -(outer m:ℝ)) (b := (outer m:ℝ))] with x hx
  change (x ∉ Ioc (-(outer m:ℝ)) (outer m:ℝ)) ↔ (outer m:ℝ) < |x|
  rw [show x ∈ Ioc (-(outer m:ℝ)) (outer m:ℝ) ↔ x ∈ Icc (-(outer m:ℝ)) (outer m:ℝ) from hx,
    mem_Icc,←abs_le,not_le]

theorem full_cost (ha : Signal p A) (hr : Chain s (last k (outer m)) R)
    (D : ℕ → ℕ → Formula) :
    let X := tick k (outer m)
    p.cost (paint X D R) (p.fit A) = total (charge p A X D) R + tailBill p A m := by
  intro X
  have hx := tick_mono k (outer m)
  have hi : Integrable (fun x => Knots.bill p A x (paint X D R x)) p.source :=
    row_int (fitted_cross (paint_signal p X D R) ha) _
  let I := Ioc (X 0:ℝ) (X (last k (outer m)):ℝ)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hf : Iᶜ =ᵐ[p.source] exterior m := by
    simp only [I,X,tick_stop,tick_start]
    exact exterior_ae p m
  rw [cost,J_row (fitted_cross (paint_signal p X D R) ha)]
  change (∫ x, Knots.bill p A x (paint X D R x) ∂p.source) = _
  rw [←integral_add_compl hI hi]
  refine congrArg₂ (· + ·) (route_bill ha hx hr D) ?_
  rw [tailBill,←setIntegral_congr_set hf]
  apply setIntegral_congr_fun hI.compl
  intro x hx'
  exact congrArg (Knots.bill p A x) (outside_zero (D := D) hx hr (show x ∉ I from hx'))

end Wits.Gaussian.V13.Design.Mesh
