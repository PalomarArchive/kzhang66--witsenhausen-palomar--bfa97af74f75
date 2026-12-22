/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshInterval
public import Wits.V13MeshTolerance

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

abbrev Offers := ℕ → ℕ → ℕ → Formula

def quote (a : Plant) (q : ℕ) (X : ℕ → ℚ) (F : Offers) (e : ℚ) (i j l : ℕ) :=
  segmentMeter a q (X i) (X j) (F i j l).1 (F i j l).2 e

def winner (a : Plant) (q : ℕ) (X : ℕ → ℚ) (F : Offers) (e : ℚ) (b i j : ℕ) :=
  arg (quote a q X F e i j) b

def tableM (a : Plant) (q : ℕ) (X : ℕ → ℚ) (F : Offers) (e : ℚ) (b : ℕ) : Matrix :=
  fun i j => quote a q X F e i j (winner a q X F e b i j)

noncomputable def trueCost (p : Parameters) (A : ℝ → ℝ) (X : ℕ → ℚ) (F : Offers)
    (i j l : ℕ) :=
  segment p A (X i) (X j) (F i j l).1 (F i j l).2

theorem unit_error (h : Matches a p) (q : ℕ) {X : ℕ → ℚ} (hx : Monotone X)
    (F : Offers) {e : ℚ} (he : 0 < e) (hij : i ≤ j) (l : ℕ) :
    |(quote a q X F e i j l:ℝ)-trueCost p ((output h).U q) X F i j l| ≤ e :=
  (segmentMeter_ok h q (hx hij) _ _).ok he

theorem winners (h : Matches a p) (q : ℕ) {X : ℕ → ℚ} (hx : Monotone X)
    (F : Offers) {e : ℚ} (he : 0 < e) (b : ℕ) (hij : i ≤ j) :
    let l := winner a q X F e b i j
    let c := tableM a q X F e b
    let g := trueCost p ((output h).U q) X F i j
    l ≤ b ∧ g l ≤ (c i j:ℝ)+e ∧ ∀ m ≤ b, (c i j:ℝ) ≤ g m + e := by
  intro l c g
  have hs := arg_spec (quote a q X F e i j) b
  refine ⟨hs.1,?_,?_⟩
  · have hr : - (e:ℝ) ≤ (c i j:ℝ) - g l := (abs_le.mp (unit_error h q hx F he hij l)).1
    linarith
  intro k hk
  exact le_trans (Rat.cast_le.mpr (hs.2 _ hk))
    (sub_le_iff_le_add'.mp (abs_le.mp (unit_error h q hx F he hij k)).2)

end Wits.Gaussian.V13.Design.Mesh
