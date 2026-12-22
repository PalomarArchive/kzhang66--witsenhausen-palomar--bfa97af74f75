/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideStrip

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {g : Set ℝ} {e : ℝ → ℝ} {c L ρ σ : ℝ} {i j : ℕ}

variable {δ β : ℝ}
/- Normalized source x, displacement e(x), and aspect ratio β=σ/a. -/
def apart (β δ d : ℝ) (g : Set ℝ) (e : ℝ → ℝ) :=
  ∀ x ∈ g, ∀ y ∈ g, |β*(x-y)+(e x-e y)| < δ ∨ d < |β*(x-y)+(e x-e y)|
def shiftBy (β L : ℝ) (i : ℕ) := (i:ℝ)*L/β

theorem exclude (hs : apart β δ d g e) (hb : 0 < β) (hd : 0 < L)
    (hl : δ+w < L) (hu : n*L < d) (hij : i < j) (hj : j < n)
    (hi' : band g e w (shiftBy β L i) q) (hj' : band g e w (shiftBy β L j) q) :
    False := by
  let u := q.1+shiftBy β L i
  let v := q.1+shiftBy β L j
  have h₁ : |q.2-e u| ≤ w/2 := hi'.2
  have h₂ : |q.2-e v| ≤ w/2 := hj'.2
  rw [abs_le] at h₁ h₂
  have he : β*(v-u) = ((j:ℝ)-i)*L := by
    unfold v u shiftBy
    field_simp
    ring
  have ha : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have hz : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_right ha hd.le
  have ht := mul_le_mul_of_nonneg_right hz hd.le
  have hn : 0 ≤ (i:ℝ)*L := by positivity
  have hr : |e v-e u| ≤ w := abs_le.mpr (by constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2])
  have hk : 0 ≤ δ := by
    rcases hs u hi'.1 u hi'.1 with h|h
    · exact (abs_nonneg _).trans h.le
    simp at h
    linarith [show 0 ≤ (n:ℝ)*L by positivity]
  have hp : 0 ≤ β*(v-u)+(e v-e u) := by
    linarith [(abs_le.mp hr).1]
  have hh := hs v hj'.1 u hi'.1
  rw [abs_of_nonneg hp] at hh
  rcases hh with h|h <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
end Wits.Gaussian.Wide

