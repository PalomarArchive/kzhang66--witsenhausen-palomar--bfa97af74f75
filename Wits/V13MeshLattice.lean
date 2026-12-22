/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshBound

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

def last (k R : ℕ) := 2*R*(k+1)
def tick (k R i : ℕ) : ℚ := i/((k:ℚ)+1)-R
noncomputable def floorIndex (k R : ℕ) (x : ℝ) := ⌊(x+R)*((k:ℝ)+1)⌋₊
def offers (k R : ℕ) : Offers := fun _ _ z =>
  (tick k R (min (Nat.unpair z).1 (last k R)),tick k R (min (Nat.unpair z).2 (last k R)))
def count (k R : ℕ) := (last k R+1)^2

theorem tick_mono (k R : ℕ) : Monotone (tick k R) :=
  fun _ _ hij => sub_le_sub_right (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) _

theorem floor_mono (k R : ℕ) : Monotone (floorIndex k R) :=
  fun _ _ hij => Nat.floor_mono (mul_le_mul_of_nonneg_right (add_le_add hij le_rfl) (by positivity))

theorem floor_left (k R : ℕ) : floorIndex k R (-(R:ℝ)) = 0 := by simp [floorIndex]

theorem floor_right (k R : ℕ) : floorIndex k R (R:ℝ) = last k R := by
  unfold floorIndex
  rw [show ((R:ℝ)+R)*((k:ℝ)+1) = ((last k R:ℕ):ℝ) by unfold last;push_cast;ring]
  exact Nat.floor_natCast _

theorem rounded (k R : ℕ) (hx : |x| ≤ R) :
    let i := floorIndex k R x
    i ≤ last k R ∧ |x-(tick k R i:ℝ)| ≤ (step k:ℝ) ∧ |(tick k R i:ℝ)| ≤ R := by
  intro i
  have hh := abs_le.mp hx
  have he : 0 ≤ x+(R:ℝ) := by linarith
  have hp : 0 < (k:ℝ)+1 := by positivity
  have hl : (i:ℝ) ≤ (x+R)*((k:ℝ)+1) := Nat.floor_le (by positivity)
  have hu : (x+R)*((k:ℝ)+1) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ := (div_le_iff₀ hp).mpr hl
  refine ⟨(floor_mono k R hh.2).trans_eq (floor_right _ _),?_,?_⟩
  · rw [tick,Algo.step]
    push_cast
    rw [abs_of_nonneg (by linarith only [h₁] : 0 ≤ x-((i:ℝ)/((k:ℝ)+1)-R))]
    field_simp
    linarith only [hu]
  rw [tick,abs_le]
  push_cast
  have h₀ : 0 ≤ (i:ℝ)/((k:ℝ)+1) := by positivity
  constructor <;> linarith [hh.2]

theorem offered (k R i j x y : ℕ) (hx : x ≤ last k R) (hy : y ≤ last k R) :
    Nat.pair x y ≤ count k R ∧ offers k R i j (Nat.pair x y) = (tick k R x,tick k R y) := by
  refine ⟨(Nat.pair_lt_max_add_one_sq x y).le.trans ?_,?_⟩
  · unfold count
    gcongr
    exact max_le hx hy
  simp [offers,min_eq_left hx,min_eq_left hy]

end Wits.Gaussian.V13.Design.Mesh
