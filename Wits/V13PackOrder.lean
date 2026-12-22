/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

def Apart (P : Set ℝ) (d : ℝ) := ∀ a ∈ P, ∀ b ∈ P, a ≠ b → d ≤ |a-b|
def Far (P : Set ℝ) (x r h : ℝ) := ∀ a ∈ P, r ≤ |x-a| + 2*h
def Rel (P : Set ℝ) (d h x y : ℝ) := Far P x (infDist y (grid d)) h

theorem Rel.mono (hr : Far P x r h) (hy : infDist y (grid d) ≤ r) :
    Rel P d h x y := fun a ha => hy.trans (hr a ha)

theorem small_move (hh : 0 ≤ r) (hu : |u| ≤ h) (hr : Far P x r h) :
    Far P (x+u) (abs (r - |u|)) h := by
  intro a ha
  have hi := abs_sub_le x (x+u) a
  rw [show x-(x+u) = -u by ring,abs_neg] at hi
  exact abs_le.mpr ⟨by linarith [abs_nonneg (x+u-a),abs_nonneg u],by linarith [hr a ha]⟩

theorem large_move (ha : Apart P d) (hr : Far P x r h) (hd : 2*r ≤ d)
    (hu : |u| ≤ h) :
    Far P (x+u) (r+|u|) h ∨ Far P (x-u) (r+|u|) h := by
  by_contra bad
  unfold Far at bad
  push_neg at bad
  obtain ⟨⟨a,h1,h2⟩,b,h3,h4⟩ := bad
  have hl := abs_le.mp (le_refl |u|)
  have he := abs_le.mp (le_refl |x+u-a|)
  have hf := abs_le.mp (le_refl |x-u-b|)
  by_cases hab : a=b
  · subst b
    have h0 := hr a h1
    rcases le_total 0 u with hx|hx
    · rw [abs_of_nonneg hx] at h2 h4
      rcases le_total a x with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h0
        linarith [he.2]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at h0
      linarith [hf.1]
    rw [abs_of_nonpos hx] at h2 h4
    rcases le_total a x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h0
      linarith [hf.2]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at h0
    linarith [he.1]
  have hn := ha a h1 b h3 hab
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn
    linarith [he.2,hf.1,hl.1]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
  linarith [he.1,hf.2,hl.2]
end Wits.Gaussian.V13.Fin.Pack
