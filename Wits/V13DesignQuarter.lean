/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignSquare

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

def diff (u v w z : ℝ) := u+v*z-w
def peak (ℓ u v w : ℝ) := max |diff u v w (-ℓ/2)| |diff u v w (ℓ/2)|
theorem peak_all (hx : x ∈ span ℓ) (u v w : ℝ) : |diff u v w x| ≤ peak ℓ u v w := by
  have ha := abs_le.mp (le_max_left |diff u v w (-ℓ/2)| |diff u v w (ℓ/2)|)
  have hb := abs_le.mp (le_max_right |diff u v w (-ℓ/2)| |diff u v w (ℓ/2)|)
  rw [abs_le]
  unfold peak diff at *
  rcases le_total 0 v with hv|hv
  · constructor <;> linarith only [ha.1,hb.2,mul_le_mul_of_nonneg_left hx.1 hv,
      mul_le_mul_of_nonneg_left hx.2 hv]
  constructor <;> linarith only [ha.2,hb.1,mul_le_mul_of_nonpos_left hx.1 hv,
    mul_le_mul_of_nonpos_left hx.2 hv]

theorem large_quarter (hl : 0 < ℓ) (u v w : ℝ) :
    ∃ a b, Icc a b ⊆ span ℓ ∧ b-a = ℓ/4 ∧
      ∀ x ∈ Icc a b, peak ℓ u v w/2 ≤ |diff u v w x| := by
  have hz : |v| * ℓ ≤ 2*peak ℓ u v w := by
    have he := (abs_sub (diff u v w (ℓ/2)) (diff u v w (-ℓ/2))).trans
      (add_le_add (le_max_right |diff u v w (-ℓ/2)| _) (le_max_left _ |diff u v w (ℓ/2)|))
    rw [show diff u v w (ℓ/2) - diff u v w (-ℓ/2) = v*ℓ by unfold diff;ring,
        abs_mul,abs_of_pos hl] at he
    unfold peak;linarith only [he]
  have hh (s x : ℝ) (hs : peak ℓ u v w = |diff u v w s|) (hx : |s-x| ≤ ℓ/4) :
      peak ℓ u v w/2 ≤ |diff u v w x| := by
    have he := abs_sub_le (diff u v w s) (diff u v w x) 0
    rw [sub_zero,sub_zero,show diff u v w s - diff u v w x = v*(s-x) by unfold diff;ring,
      abs_mul,←hs] at he
    linarith only [hz,he,mul_le_mul_of_nonneg_left hx (abs_nonneg v)]
  rcases max_choice |diff u v w (-ℓ/2)| |diff u v w (ℓ/2)| with h|h
  · refine ⟨-ℓ/2,-ℓ/4,Icc_subset_Icc le_rfl (by linarith),by ring,?_⟩
    exact fun x hx => hh _ x h (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
  refine ⟨ℓ/4,ℓ/2,Icc_subset_Icc (by linarith) le_rfl,by ring,?_⟩
  exact fun x hx => hh _ x h (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
end Design

end Wits.Gaussian.V13
