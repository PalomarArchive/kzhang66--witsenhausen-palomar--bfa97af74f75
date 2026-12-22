/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StagePressure

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}

def side (α b r : ℝ) := b/2-min (rate α*r/b) (α*b)
def cell (f g : ℝ → ℝ) (α b v : ℝ) :=
  Ioc (v-side α b (f v)) (v+side α b (g v))
theorem side_bounds (ha : 0 < α) (ha' : α < 1/16) (hb : 0 < b) (hr : 0 ≤ u) :
    0 < side α b u ∧ side α b u ≤ b/2 := by
  have h := rate_pos ha'
  unfold side
  exact ⟨sub_pos.mpr ((min_le_right _ _).trans_lt (by nlinarith)),
    sub_le_self _ (le_min (by positivity) (by positivity))⟩

theorem sided (ha : 0 < α) (ha' : α < 1/16) (hb : 0 < b) (hr : 0 ≤ u) (hs : 0 ≤ v)
    (hh : (1-α)*b ≤ d) (hl : b*(b-d) ≤ rate α*(u+v)) :
    side α b u + side α b v ≤ d := by
  have h := rate_pos ha'
  have h1 : 0 ≤ rate α*u/b := by positivity
  have h2 : 0 ≤ rate α*v/b := by positivity
  have h3 : b-d ≤ rate α*u/b+rate α*v/b := by
    rw [← add_div,le_div_iff₀ hb]
    linarith
  unfold side
  simp only [min_def]
  split_ifs <;>linarith [mul_pos ha hb]

theorem short_cell (ha : 0 < α) (ha' : α < 1/16) (hb : 0 < b) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : x^2 = b^2-4*(u+v)) :
    x^3 ≤ b^2*(side α b u+side α b v) := by
  have h1 : x ≤ b := by nlinarith
  have h2 : (1-2*α)*b ≤ side α b u+side α b v := by
    unfold side
    linarith [min_le_right (rate α*u/b) (α*b),min_le_right (rate α*v/b) (α*b)]
  rcases le_total x ((1-2*α)*b) with h|h
  · rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hx h1 2) (h.trans h2) hx (sq_nonneg _)
  have h3 : b^2*(side α b u+side α b v) ≥ b^2*(b-rate α*(u+v)/b) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold side
    rw [mul_add,add_div]
    linarith [min_le_left (rate α*u/b) (α*b),min_le_left (rate α*v/b) (α*b)]
  have h4 : 3*(1-4*α)*b^2 ≤ b^2+b*x+x^2 := by
    have h5 := pow_le_pow_left₀ (show 0 ≤ (1-2*α)*b from
      mul_nonneg (by linarith) hb.le) h 2
    nlinarith only [h5,mul_le_mul_of_nonneg_left h hb.le,mul_nonneg ha.le (sq_nonneg b),sq_nonneg (α*b)]
  have h6 : u+v ≤ (b-x)*b/2 := by nlinarith [sq_nonneg (b-x)]
  apply le_trans _ h3
  rw [mul_sub,← mul_div_assoc,sq b, mul_assoc b b (rate α*(u+v)),mul_div_cancel_left₀ _ hb.ne']
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos hb (rate_pos ha')).le
  unfold rate at *
  linarith only [mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h1),h7]

end Wits.Gaussian.Stage
