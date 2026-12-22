/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotChoice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

abbrev Rules (C : Finset ℚ) := (↥C → Bool) → Formula
abbrev Tests (C : Finset ℚ) := (↥C → Bool) → Decision

variable {C D : Finset ℚ}
def send (C : Finset ℚ) (E : Rules C) (x : ℝ) := line (E (address C x)) x
def back (h : C ⊆ D) (j : ↥D → Bool) (i : ↥C) := j ⟨i.val,h i.property⟩
def selected (h : C ⊆ D) (E : Rules C) (V : Tests D) : Rules D :=
  fun j => (V j).read (E (back h j))

theorem send_on (E : Rules C) {j : ↥C → Bool} (hx : x ∈ region C j) :
    send C E x = line (E j) x := by
  rw [send, show address C x = j from hx]

theorem retained (h : C ⊆ D) (E : Rules C) (V : Tests D) (j : ↥D → Bool)
    (he : (V j).proposedHigh < (V j).low)
    (hv : valid p A (region D j) m r (E (back h j)) (V j)) (hr : 0 < r)
    (hx : x ∈ region D j) : send D (selected h E V) x = send C E x := by
  have hh : address C x = back h j := by
    rw [←show address D x = j from hx]
    rfl
  rw [send_on _ hx,selected,(decision_sound hv hr).2.2.2 he,send,hh]

theorem send_signal (p : Parameters) (E : Rules C) : Signal p (send C E) := by
  have he : send C E = fun x => ∑ j, (region C j).indicator (line (E j)) x := by
    ext x
    symm
    rw [Finset.sum_eq_single_of_mem (address C x) (Finset.mem_univ _) (fun j _ hj =>
      indicator_of_notMem (show x ∉ region C j from fun h => hj (Eq.symm h)) _),
      indicator_of_mem (show x ∈ region C (address C x) from rfl)]
    rfl
  have hf : Measurable (send C E) := by
    rw [he]
    exact Finset.measurable_sum _ fun j _ => (line_ok p (E j)).1.indicator (connected C j).measurableSet
  refine ⟨hf,?_⟩
  have hs : (fun x => send C E x^2) = fun x => ∑ j, (region C j).indicator (fun y => line (E j) y^2) x := by
    ext x
    symm
    rw [Finset.sum_eq_single_of_mem (address C x) (Finset.mem_univ _) (fun j _ hj =>
      indicator_of_notMem (show x ∉ region C j from fun h => hj (Eq.symm h)) _),
      indicator_of_mem (show x ∈ region C (address C x) from rfl)]
    rfl
  rw [hs]
  exact integrable_finsetSum _ fun j _ => (line_ok p (E j)).2.indicator (connected C j).measurableSet

theorem send_exact (ha : Signal p A) (E : Rules C) :
    p.cost (send C E) (p.fit A) = ∑ j, expense p A (region C j) (E j) := by
  have hg := fitted_cross (send_signal p E) ha
  rw [cost,J_row hg,(partition p C).sum_integrals (row_int hg _)]
  apply Finset.sum_congr rfl
  intro j _
  unfold expense
  apply setIntegral_congr_fun (connected C j).measurableSet
  intro x hx
  dsimp only
  rw [send_on _ hx]
  rfl

def accepted (p : Parameters) (A : ℝ → ℝ) (r : ℝ) (h : C ⊆ D) (E : Rules C) (V : Tests D) :=
  ∀ j, valid p A (region D j) (centroid p (region D j)) r (E (back h j)) (V j)

theorem assemble (ha : Signal p A) (hr : 0 < r) {h : C ⊆ D} {E : Rules C} {V : Tests D}
    (hk : accepted p A r h E V) :
    (∀ j, 0 < (selected h E V j).1) ∧
    p.cost (send D (selected h E V)) (p.fit A) ≤ table (partition p D) A+r := by
  refine ⟨fun j => (decision_sound (hk j) hr).1,?_⟩
  rw [send_exact ha]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (decision_sound (hk j) hr).2.1)
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at hb
  have hw : ∑ j, p.source.real (region D j) = 1 := (partition p D).sum_weights p.source
  rw [hw,one_mul] at hb
  exact hb
end Knots

end Wits.Gaussian.V13
